#ifndef LEAN_EVM_BATCH_WORKER_STARTUP_H
#define LEAN_EVM_BATCH_WORKER_STARTUP_H

/* Included only when compiling the CLI's generated Main.c. Lean 4.33 starts
 * libuv during native initialization, before lean_run_main reads its stack
 * environment option. Its default 1 GiB thread stack prevents a worker from
 * starting under a smaller address-space cap. Set the worker stack before that
 * initialization, and keep process-based batch concurrency out of Lean's task
 * pool. The normal CLI entry and the browser executable retain their defaults.
 *
 * This is ordinary C entry-point delegation: no platform-specific constructors,
 * environment mutation, generated-file patching, or decompiler code lives here.
 */
#include <lean/lean.h>

extern lean_object *lean_internal_set_thread_stack_size(size_t size);
int lean_evm_cli_entry(int argc, char **argv);

static int lean_evm_is_batch_worker = 0;

int main(int argc, char **argv) {
    /* Lean's clang sysroot omits string.h; its builtin has strcmp semantics. */
    lean_evm_is_batch_worker = argc == 2 && __builtin_strcmp(argv[1], "batch-worker") == 0;
    if (lean_evm_is_batch_worker) {
        /* Returns the immediate Unit value; this operation allocates nothing. */
        (void)lean_internal_set_thread_stack_size(8 * 1024 * 1024);
        /* A panic's Inhabited default must never become a completed record. */
        lean_set_exit_on_panic(true);
        lean_set_panic_messages(true);
    }
    return lean_evm_cli_entry(argc, argv);
}

static void lean_evm_init_task_manager(void) {
    if (lean_evm_is_batch_worker) {
        lean_init_task_manager_using(0);
    } else {
        lean_init_task_manager();
    }
}

/* Apply to the generated entry after declaring and defining the delegates. */
#define main lean_evm_cli_entry
#define lean_init_task_manager lean_evm_init_task_manager

#endif
