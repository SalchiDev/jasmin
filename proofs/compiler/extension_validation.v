Require Import 
  compiler_util 
  expr 
  arch_decl 
  arch_extra 
  arch_params.

Definition extension_validation_error (ii : instr_info) (msg : string) :=
  {|
    pel_msg := compiler_util.pp_s msg;
    pel_fn := None;
    pel_fi := None;
    pel_ii := Some ii;
    pel_vi := None;
    pel_pass := Some "extension_validation"%string;
    pel_internal := false;
  |}.
  
Section EXTENSION_VALIDATION.
Context `{asm_e : asm_extra}.
Context `{asmop : asmOp extended_op}.

Definition check_extensions_instruction (evp : extension_validation_params) (arch_exts : arch_extensions) (i : asm_i) : cexec unit :=
  let 'MkAI ii ir := i in
  match ir with
  | AsmOp aop _ =>
      evp_check_extension evp arch_exts ii (BaseOp (None, aop))
  | _ => ok tt
  end.

Definition check_extensions (evp : extension_validation_params) (arch_exts : arch_extensions) (p : asm_prog) : cexec unit :=
  allM
    (fun '(_, fd) =>
      allM (check_extensions_instruction evp arch_exts) fd.(asm_fd_body))
    p.(asm_funcs).

End EXTENSION_VALIDATION.