From L3 Require lin3s9_sim.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s10_sim lin3s11_abs lin3s11_tape lin3s11_frame lin3s11_chain.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition msS : list smac := [try_chainS; try_iterV_s; try_ddj_s].
Lemma msS_sound : Forall SMSound msS.
Proof. repeat constructor; [exact try_chainS_sound|exact try_iterV_s_sound|exact try_ddj_s_sound]. Qed.
Fixpoint firstS (ms : list smac) (i : nat) (c : scfg) : option (nat * (scfg * N)) :=
  match ms with
  | [] => None
  | f :: ms' => match f c with Some r => Some (i, r) | None => firstS ms' (S i) c end
  end.
Lemma firstS_sound ms : Forall SMSound ms -> forall i c j c' k, firstS ms i c = Some (j, (c', k)) -> LB (sden c) (sden c') k.
Proof.
  induction 1 as [|f ms Hf _ IH]; intros i c j c' k H; cbn [firstS] in H; [discriminate|].
  destruct (f c) as [[c1 k1]|] eqn:E.
  - injection H as _ <- <-. exact (Hf _ _ _ E).
  - exact (IH _ _ _ _ _ H).
Qed.
Definition smallZ (Z : list titem) : bool := forallb (fun t => match t with TRun _ => true | TReg p0 _ => Nat.leb p0 200 end) Z.
Definition bigFD (v : lmv) : bool :=
  match vR v with
  | [] => match vdec v with Some (FO q0 _, _) => Nat.ltb 4096 q0 | _ => false end
  | _ => false
  end.
Definition move41 (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if bigFD v then None else
    match firstM (ms41 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL lin3s9_sim.ms39 c
  end.
Lemma move41_eq c r : move41 c = Some r -> move40 c = Some r.
Proof.
  unfold move41, move40. destruct (mklmv c) as [v|]; [|exact (fun h => h)].
  destruct (bigFD v); [discriminate|]. rewrite ms41_first. exact (fun h => h).
Qed.
Theorem move41_sound c j c' k : move41 c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof. intro H. exact (move40_sound _ _ _ _ (move41_eq _ _ H)). Qed.
