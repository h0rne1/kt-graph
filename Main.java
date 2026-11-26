import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.PriorityQueue;
import java.util.StringJoiner;

public class Main {
    private static final int N = 6;
    private static final int A = 0;
    private static final int B = 1;
    private static final int F = 5;
    private static final long INF = Long.MAX_VALUE;

    private static final class Edge {
        final int from;
        final int to;
        final int weight;

        Edge(char from, char to, int weight) {
            this(from - 'A', to - 'A', weight);
        }

        Edge(int from, int to, int weight) {
            this.from = from;
            this.to = to;
            this.weight = weight;
        }
    }

    private static final class QueueEntry {
        final int vertex;
        final long distance;

        QueueEntry(int vertex, long distance) {
            this.vertex = vertex;
            this.distance = distance;
        }
    }

    private static final class Paths {
        final long[] distance = new long[N];
        final int[] previous = new int[N];
        final int source;

        Paths(int source) {
            this.source = source;
            Arrays.fill(distance, INF);
            Arrays.fill(previous, -1);
            distance[source] = 0;
        }

        String pathTo(int target) {
            if (distance[target] == INF) {
                return "пути нет";
            }
            List<Integer> path = new ArrayList<>();
            for (int vertex = target; vertex != -1; vertex = previous[vertex]) {
                path.add(vertex);
                if (vertex == source) {
                    break;
                }
            }
            Collections.reverse(path);
            StringJoiner route = new StringJoiner(" → ");
            for (int vertex : path) {
                route.add(String.valueOf(name(vertex)));
            }
            return route.toString();
        }
    }

    private static final class BellmanFordResult {
        final Paths paths;
        final boolean[] affectedByNegativeCycle;

        BellmanFordResult(Paths paths, boolean[] affectedByNegativeCycle) {
            this.paths = paths;
            this.affectedByNegativeCycle = affectedByNegativeCycle;
        }
    }

    private static final class DisjointSets {
        private final int[] parent = new int[N];
        private final int[] size = new int[N];
        private int components = N;

        DisjointSets() {
            for (int vertex = 0; vertex < N; vertex++) {
                parent[vertex] = vertex;
                size[vertex] = 1;
            }
        }

        int find(int vertex) {
            if (parent[vertex] != vertex) {
                parent[vertex] = find(parent[vertex]);
            }
            return parent[vertex];
        }

        boolean union(int first, int second) {
            int rootFirst = find(first);
            int rootSecond = find(second);
            if (rootFirst == rootSecond) {
                return false;
            }
            if (size[rootFirst] < size[rootSecond]) {
                int temporary = rootFirst;
                rootFirst = rootSecond;
                rootSecond = temporary;
            }
            parent[rootSecond] = rootFirst;
            size[rootFirst] += size[rootSecond];
            components--;
            return true;
        }
    }

    private static List<List<Edge>> adjacency(List<Edge> edges, boolean undirected) {
        List<List<Edge>> graph = new ArrayList<>();
        for (int vertex = 0; vertex < N; vertex++) {
            graph.add(new ArrayList<>());
        }
        for (Edge edge : edges) {
            graph.get(edge.from).add(edge);
            if (undirected) {
                graph.get(edge.to).add(new Edge(edge.to, edge.from, edge.weight));
            }
        }
        return graph;
    }

    private static Paths dijkstra(List<Edge> edges, int source, boolean undirected) {
        List<List<Edge>> graph = adjacency(edges, undirected);
        Paths paths = new Paths(source);
        PriorityQueue<QueueEntry> queue = new PriorityQueue<>(
                Comparator.comparingLong(entry -> entry.distance));
        queue.add(new QueueEntry(source, 0));

        while (!queue.isEmpty()) {
            QueueEntry entry = queue.remove();
            if (entry.distance != paths.distance[entry.vertex]) {
                continue;
            }
            for (Edge edge : graph.get(entry.vertex)) {
                long candidate = entry.distance + edge.weight;
                if (candidate < paths.distance[edge.to]) {
                    paths.distance[edge.to] = candidate;
                    paths.previous[edge.to] = entry.vertex;
                    queue.add(new QueueEntry(edge.to, candidate));
                }
            }
        }
        return paths;
    }

    private static BellmanFordResult bellmanFord(List<Edge> edges, int source) {
        Paths paths = new Paths(source);
        for (int pass = 1; pass < N; pass++) {
            boolean changed = false;
            for (Edge edge : edges) {
                if (paths.distance[edge.from] != INF
                        && paths.distance[edge.from] + edge.weight < paths.distance[edge.to]) {
                    paths.distance[edge.to] = paths.distance[edge.from] + edge.weight;
                    paths.previous[edge.to] = edge.from;
                    changed = true;
                }
            }
            if (!changed) {
                break;
            }
        }

        // Улучшение после N − 1 проходов выявляет влияние достижимого отрицательного цикла.
        boolean[] affected = new boolean[N];
        ArrayDeque<Integer> queue = new ArrayDeque<>();
        for (Edge edge : edges) {
            if (paths.distance[edge.from] != INF && !affected[edge.to]
                    && paths.distance[edge.from] + edge.weight < paths.distance[edge.to]) {
                affected[edge.to] = true;
                queue.add(edge.to);
            }
        }

        // Цикл влияет и на все вершины, до которых из него можно добраться.
        List<List<Edge>> graph = adjacency(edges, false);
        while (!queue.isEmpty()) {
            for (Edge edge : graph.get(queue.remove())) {
                if (!affected[edge.to]) {
                    affected[edge.to] = true;
                    queue.add(edge.to);
                }
            }
        }
        return new BellmanFordResult(paths, affected);
    }

    private static long[][] floydWarshall(List<Edge> edges) {
        long[][] distance = new long[N][N];
        for (int vertex = 0; vertex < N; vertex++) {
            Arrays.fill(distance[vertex], INF);
            distance[vertex][vertex] = 0;
        }
        for (Edge edge : edges) {
            distance[edge.from][edge.to] = Math.min(distance[edge.from][edge.to], edge.weight);
        }
        for (int via = 0; via < N; via++) {
            for (int from = 0; from < N; from++) {
                for (int to = 0; to < N; to++) {
                    if (distance[from][via] != INF && distance[via][to] != INF) {
                        distance[from][to] = Math.min(distance[from][to],
                                distance[from][via] + distance[via][to]);
                    }
                }
            }
        }
        return distance;
    }

    private static List<Edge> prim(List<Edge> edges, int source) {
        List<List<Edge>> graph = adjacency(edges, true);
        List<Edge> tree = new ArrayList<>();
        boolean[] visited = new boolean[N];
        PriorityQueue<Edge> queue = new PriorityQueue<>(Comparator.comparingInt(edge -> edge.weight));
        visited[source] = true;
        queue.addAll(graph.get(source));

        while (!queue.isEmpty() && tree.size() < N - 1) {
            Edge edge = queue.remove();
            if (visited[edge.to]) {
                continue;
            }
            tree.add(edge);
            visited[edge.to] = true;
            queue.addAll(graph.get(edge.to));
        }
        return tree;
    }

    private static List<Edge> kruskal(List<Edge> edges) {
        List<Edge> ordered = new ArrayList<>(edges);
        ordered.sort(Comparator.comparingInt(edge -> edge.weight));
        List<Edge> tree = new ArrayList<>();
        DisjointSets sets = new DisjointSets();
        for (Edge edge : ordered) {
            if (sets.union(edge.from, edge.to)) {
                tree.add(edge);
                if (tree.size() == N - 1) {
                    break;
                }
            }
        }
        return tree;
    }

    private static char name(int vertex) {
        return (char) ('A' + vertex);
    }

    private static String formatDistance(long distance) {
        return distance == INF ? "∞" : Long.toString(distance);
    }

    private static void printMatrix(long[][] distance) {
        System.out.print("    ");
        for (int vertex = 0; vertex < N; vertex++) {
            System.out.printf("%4c", name(vertex));
        }
        System.out.println();
        for (int from = 0; from < N; from++) {
            System.out.printf("%4c", name(from));
            for (long value : distance[from]) {
                System.out.printf("%4s", formatDistance(value));
            }
            System.out.println();
        }
    }

    private static long printAndCheckTree(String title, List<Edge> tree) {
        System.out.println(title);
        DisjointSets sets = new DisjointSets();
        long total = 0;
        for (Edge edge : tree) {
            System.out.printf("  %c — %c: %d тыс. руб.%n", name(edge.from), name(edge.to), edge.weight);
            total += edge.weight;
            sets.union(edge.from, edge.to);
        }
        System.out.printf("Общая стоимость: %d тыс. руб.%n", total);
        if (sets.components != 1 || tree.size() != N - 1) {
            throw new IllegalStateException("Выбранные участки не образуют остовное дерево");
        }
        System.out.printf("Проверка пройдена: все %d корпусов соединены, участков %d.%n",
                N, tree.size());
        return total;
    }

    public static void main(String[] args) {
        List<Edge> delays = List.of(
                new Edge('A', 'B', 4), new Edge('A', 'C', 2),
                new Edge('C', 'B', 1), new Edge('B', 'D', 5),
                new Edge('C', 'D', 8), new Edge('D', 'E', 2),
                new Edge('B', 'E', 10), new Edge('E', 'F', 3));

        System.out.println("Часть 1. Маршруты передачи данных");
        System.out.println("\nДейкстра. Минимальные задержки от A");
        Paths fromA = dijkstra(delays, A, false);
        for (int vertex = 0; vertex < N; vertex++) {
            System.out.printf("  %c: %s мс%n", name(vertex), formatDistance(fromA.distance[vertex]));
        }
        System.out.printf("Маршрут A → F: %s (%d мс).%n", fromA.pathTo(F), fromA.distance[F]);

        System.out.println("\nБеллман — Форд. Стоимость передачи при D → E = −2");
        List<Edge> costs = new ArrayList<>();
        for (Edge edge : delays) {
            int weight = name(edge.from) == 'D' && name(edge.to) == 'E' ? -2 : edge.weight;
            costs.add(new Edge(edge.from, edge.to, weight));
        }
        BellmanFordResult before = bellmanFord(costs, A);
        System.out.printf("Маршрут A → F: %s. Стоимость: %d баллов.%n",
                before.paths.pathTo(F), before.paths.distance[F]);

        costs.add(new Edge('E', 'B', -4));
        BellmanFordResult after = bellmanFord(costs, A);
        if (after.affectedByNegativeCycle[F]) {
            System.out.println("После добавления E → B (−4) конечного минимума для A → F нет.");
            System.out.println("Из A достижим цикл B → D → E → B стоимостью 5 − 2 − 4 = −1.");
            System.out.println("Каждый обход уменьшает стоимость на 1 балл, а из цикла есть выход E → F.");
        } else {
            System.out.printf("После добавления E → B (−4) стоимость A → F: %s баллов.%n",
                    formatDistance(after.paths.distance[F]));
        }

        System.out.println("\nФлойд — Уоршалл. Матрица минимальных задержек, мс");
        long[][] matrix = floydWarshall(delays);
        printMatrix(matrix);
        if (!Arrays.equals(matrix[A], fromA.distance)) {
            throw new IllegalStateException("Строка A отличается от результата Дейкстры");
        }
        System.out.println("Проверка пройдена: строка A совпадает с результатом Дейкстры.");

        System.out.println("\nЧасть 2. Кабельная сеть");
        List<Edge> cables = List.of(
                new Edge('A', 'B', 6), new Edge('A', 'C', 3), new Edge('B', 'C', 2),
                new Edge('B', 'D', 5), new Edge('C', 'D', 4), new Edge('C', 'E', 7),
                new Edge('D', 'E', 2), new Edge('D', 'F', 6), new Edge('E', 'F', 3));

        List<Edge> primTree = prim(cables, A);
        long primCost = printAndCheckTree("\nПрим (старт в A)", primTree);
        long kruskalCost = printAndCheckTree("\nКраскал", kruskal(cables));
        if (primCost != kruskalCost) {
            throw new IllegalStateException("Стоимости двух остовов различаются");
        }
        System.out.println("Проверка пройдена: стоимости остовов совпадают.");

        Paths treePaths = dijkstra(primTree, A, true);
        Paths fullPaths = dijkstra(cables, A, true);
        System.out.println("\nСравнение путей из A в B");
        System.out.printf("В дереве Прима: %s (%d тыс. руб.).%n", treePaths.pathTo(B), treePaths.distance[B]);
        System.out.printf("В полном графе: %s (%d тыс. руб.).%n", fullPaths.pathTo(B), fullPaths.distance[B]);
        System.out.println(treePaths.distance[B] == fullPaths.distance[B]
                ? "Путь в дереве Прима остаётся кратчайшим."
                : "Путь в дереве Прима длиннее кратчайшего пути в полном графе.");
    }
}
