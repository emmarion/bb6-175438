From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s9_flev.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s10_sim lin3s11_abs lin3s12_sweep lin3s12_sim lin3s13_sim lin3s13_resume.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition moveG (g : lmv -> bool) (c : rcfg) : option (nat * (rcfg * N)) :=
  match mklmv c with
  | Some v =>
    if g v then None else
    match firstM (ms44 v) 0 c with
    | Some r => Some r
    | None => match move9_v v c with Some r => Some (99, r) | None => None end
    end
  | None => moveL ms39F c
  end.
Theorem moveG_sound g c j c' k : moveG g c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof.
  intro H. unfold moveG in H.
  destruct (mklmv c) as [v|] eqn:Ev.
  2: { pose proof (move43_sound c j c' k) as S43. unfold move43 in S43. rewrite Ev in S43. exact (S43 H). }
  destruct (g v); [discriminate|].
  pose proof (move40_sound c) as S40. unfold move40 in S40. rewrite Ev in S40.
  rewrite <- ms41_first, <- ms42_first, <- ms43_first, ms43_split, !firstM_split in S40.
  unfold ms44 in H. rewrite firstM_split in H.
  destruct (firstM (msPre v) 0 c) as [r|]; [exact (S40 _ _ _ H)|].
  destruct (try_resume13 v c) as [[c2 k2]|] eqn:E13.
  - injection H as _ <- <-. exact (try_resume13_sound v c c2 k2 Ev E13).
  - rewrite (try_resume13_none v c E13) in S40. exact (S40 _ _ _ H).
Qed.
Fixpoint fdBitsT (lim : N) (fuel q : nat) (T : tailT) (s G bits : N) : N :=
  match fuel with
  | O => bits
  | S f =>
    if Nat.leb 2 q then
      match lin3s9_flev.flevel10 q T s G with
      | Some b => let bits' := (bits + N.of_nat (2 * q + 3))%N in
                  if N.ltb lim bits' then bits'
                  else fdBitsT lim f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N (G - b)%N bits'
      | None => bits
      end
    else bits
  end.
Definition bigFFT (lim : N) (v : lmv) : bool :=
  match vdec v, vR v with
  | Some (FO q _, s), (S0, G) :: _ =>
    if (Nat.ltb 4096 q && (tail_eqb (vT v) tE || tail_eqb (vT v) t1))%bool
    then N.ltb lim (fdBitsT lim q q (vT v) s G 0) else false
  | _, _ => false
  end.
