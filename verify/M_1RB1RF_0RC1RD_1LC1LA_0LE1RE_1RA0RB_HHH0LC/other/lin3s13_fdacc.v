From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s3_fdesc lin3s3_ret lin3s5_vdesc lin3s6_fdesc lin3s9_flev lin3s9_fresh lin3s9_tok.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s13_guard.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition flevelB6 (q : nat) (T : tailT) (s : N) : option N :=
  match roundT (enc (lin3s3_fdesc.phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) => Some (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat (lin3s6_fdesc.usedEndF6 q T) + N.of_nat c)%N
  | None => None
  end.
Definition flevelB10 (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (usedWQC (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Lemma flevelB10_eq q T s G :
  flevel10C q T s G = match flevelB10 q T s with Some b => if (b <=? G)%N then Some b else None | None => None end.
Proof.
  unfold flevel10C, flevelB10, flevelB6, lin3s6_fdesc.flevel6.
  destruct (tail_eqb T tE || tail_eqb T t1)%bool.
  - destruct (lin3s9_fresh.findp 64 1 q); [destruct (s =? _)%N; reflexivity|].
    destruct (roundT _ _) as [[[? ?] ?]|]; reflexivity.
  - destruct (roundT _ _) as [[[? ?] ?]|]; reflexivity.
Qed.
Fixpoint fdescA (fuel q : nat) (T : tailT) (s n G0 A : N) (acc : list N) {struct fuel} : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    fdescA f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                           (2%N :: lin3s9_tok.tokT q s n :: acc)
                  else (q, s, n, A, acc)
      | None => (q, s, n, A, acc)
      end
    else (q, s, n, A, acc)
  end.
Theorem fdescA_eq fuel : forall q T s n G0 A acc, (A <= G0)%N ->
  let '(q', s', n', A', acc') := fdescA fuel q T s n G0 A acc in
  fdesc11C fuel q T s n (G0 - A)%N acc = (q', s', n', (G0 - A')%N, acc').
Proof.
  induction fuel as [|f IH]; intros q T s n G0 A acc HA; cbn [fdescA fdesc11C]; [reflexivity|].
  destruct (Nat.leb 2 q); [|reflexivity].
  rewrite flevelB10_eq. destruct (flevelB10 q T s) as [b|]; [|reflexivity].
  destruct (N.leb_spec (A + b) G0) as [Hb|Hb].
  - replace (b <=? G0 - A)%N with true by (symmetry; apply N.leb_le; lia).
    replace (G0 - A - b)%N with (G0 - (A + b))%N by lia. apply IH. lia.
  - replace (b <=? G0 - A)%N with false by (symmetry; apply N.leb_gt; lia). reflexivity.
Qed.
Definition fdesc_out12_vA (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescA q q (vT v) s (vn v) G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (lin3s3_ret.stackN acc' ++ vL0 v) n' (enc (phiONC q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_out12_vA_eq v G Rt : fdesc_out12_vA v G Rt = fdesc_out12_v v G Rt.
Proof.
  unfold fdesc_out12_vA, fdesc_out12_v. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity].
  pose proof (fdescA_eq q q (vT v) s (vn v) G 0%N [] ltac:(lia)) as E.
  destruct (fdescA q q (vT v) s (vn v) G 0%N []) as [[[[q' s'] n'] A'] acc'].
  rewrite N.sub_0_r in E. rewrite E. reflexivity.
Qed.
Definition try_fdesc12_vA (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_out12_vA v G (Some Rt)
  | [] => fdesc_out12_vA v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdesc12_vA_eq v c : try_fdesc12_vA v c = try_fdesc12_v v c.
Proof.
  unfold try_fdesc12_vA, try_fdesc12_v. destruct (_ || _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; rewrite ?fdesc_out12_vA_eq; reflexivity.
Qed.
Definition try_fdesc13_vA (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_fdescB_v v c with Some r => Some r | None => try_fdesc12_vA v c end.
Lemma try_fdesc13_vA_eq v c : try_fdesc13_vA v c = try_fdesc13_v v c.
Proof. unfold try_fdesc13_vA, try_fdesc13_v. rewrite try_fdesc12_vA_eq. reflexivity. Qed.
Fixpoint fdBitsA (lim : N) (fuel q : nat) (T : tailT) (s G0 A bits : N) : N :=
  match fuel with
  | O => bits
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    let bits' := (bits + N.of_nat (2 * q + 3))%N in
                    if N.ltb lim bits' then bits'
                    else fdBitsA lim f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N G0 (A + b)%N bits'
                  else bits
      | None => bits
      end
    else bits
  end.
Theorem fdBitsA_eq lim fuel : forall q T s G0 A bits, (A <= G0)%N ->
  fdBitsA lim fuel q T s G0 A bits = fdBitsT lim fuel q T s (G0 - A)%N bits.
Proof.
  induction fuel as [|f IH]; intros q T s G0 A bits HA; cbn [fdBitsA fdBitsT]; [reflexivity|].
  destruct (Nat.leb 2 q); [|reflexivity].
  rewrite <- flevel10C_eq, flevelB10_eq. destruct (flevelB10 q T s) as [b|]; [|reflexivity].
  destruct (N.leb_spec (A + b) G0) as [Hb|Hb].
  - replace (b <=? G0 - A)%N with true by (symmetry; apply N.leb_le; lia).
    destruct (N.ltb lim _); [reflexivity|].
    replace (G0 - A - b)%N with (G0 - (A + b))%N by lia. apply IH. lia.
  - replace (b <=? G0 - A)%N with false by (symmetry; apply N.leb_gt; lia). reflexivity.
Qed.
Definition bigFFTA (lim : N) (v : lmv) : bool :=
  match vdec v, vR v with
  | Some (FO q _, s), (S0, G) :: _ =>
    if (Nat.ltb 4096 q && (tail_eqb (vT v) tE || tail_eqb (vT v) t1))%bool
    then N.ltb lim (fdBitsA lim q q (vT v) s G 0 0) else false
  | _, _ => false
  end.
Lemma bigFFTA_eq lim v : bigFFTA lim v = bigFFT lim v.
Proof.
  unfold bigFFTA, bigFFT. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
  destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  rewrite fdBitsA_eq by lia. rewrite N.sub_0_r. reflexivity.
Qed.
