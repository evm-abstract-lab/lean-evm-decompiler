#define _GNU_SOURCE
#include <execinfo.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <sys/time.h>
#include <unistd.h>

/* Diagnostic-only preload: record fixed-size raw stacks at 100 Hz CPU time.
   It is never linked into a production binary or used for speed claims. */
static int stacks_fd = -1;
static void sample(int sig) {
  (void)sig;
  void *frames[96] = {0};
  backtrace(frames, 96);
  if (stacks_fd >= 0) write(stacks_fd, frames, sizeof(frames));
}

__attribute__((constructor)) static void start_sampling(void) {
  const char *path = getenv("SWARM_PROFILE_STACKS");
  if (!path) return;
  stacks_fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
  if (stacks_fd < 0) return;
  char maps_path[4096];
  snprintf(maps_path, sizeof(maps_path), "%s.maps", path);
  int src = open("/proc/self/maps", O_RDONLY);
  int dst = open(maps_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
  char buffer[8192];
  ssize_t n;
  if (src >= 0 && dst >= 0) while ((n = read(src, buffer, sizeof(buffer))) > 0) write(dst, buffer, n);
  if (src >= 0) close(src);
  if (dst >= 0) close(dst);
  void *warm[2];
  backtrace(warm, 2);
  struct sigaction action = {0};
  action.sa_handler = sample;
  action.sa_flags = SA_RESTART;
  sigemptyset(&action.sa_mask);
  sigaction(SIGPROF, &action, NULL);
  struct itimerval interval = {{0,10000},{0,10000}};
  setitimer(ITIMER_PROF, &interval, NULL);
}
