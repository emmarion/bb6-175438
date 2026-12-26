From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3e23_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d26_debris lin3d28_dd lin3d44_partial lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e63_step lin3e65_const lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e22_stop lin3e71_step lin3e74_cyc.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
#[local] Set Default Proof Using "All".
Section Ctr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Variable k0 : nat.
Hypothesis Hk0 : (k0 < kOf l)%nat.
Local Notation FbK Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) k0 Fb0 (kOf l - k0)).
Local Notation RSK Fb0 R0 := (RS (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) (xqN (m0 + 2)) k0 Fb0 R0 (kOf l - k0)).
Lemma HNl : NumL l. Proof using HR. exact (proj1 (proj2 HR)). Qed.
Lemma HLl : LockedL m0 l. Proof using HR. exact (proj1 (proj2 (proj2 HR))). Qed.
Theorem counter_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->* SA p KAc gAn gBn k (FbK Fb0) (RSK Fb0 R0).
Proof.
  intros HW HF HG. destruct HR as ((HKA & HKB & MA & MB & _) & HN & HL & HNA). destruct HN as (Hp & HgA & HgB & HC).
  pose proof (k_le m0 l Hm HNl HLl) as KL. pose proof (lev_pa m0 l Hm HNl HLl) as Pa. pose proof (lev_am m0 l Hm HNl HLl) as Am.
  pose proof (counter_okF p c K kap gA gB (lNA l) 0 Hp HgA HgB HC (kOK_KfL p Hp) KAc KBc (m0 + 5)%nat jw j0 k0 (k - k0)%nat Fb0 R0 HF HKA HKB MA
           (MB (Z.to_nat 0)) HW ltac:(lia) ltac:(lia) ltac:(lia) (body_from m0 l Hm HNl HLl HNA k0 (k - k0) Fb0 ltac:(lia) HG)) as X.
  replace (k0 + (k - k0))%nat with k in X by lia. exact X.
Qed.
Definition StopSt (Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (lin3t_round.tc lin3t_round.t1 *> [S0]^^(Z.to_nat (24 * L + zAi k)) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Theorem stop_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->* StopSt (FbK Fb0) (RSK Fb0 R0).
Proof.
  intros HW HF HG. eapply evstep_trans; [exact (counter_real jw j0 Fb0 R0 HW HF HG)|].
  destruct HNl as (Hp & HgA & HgB & HC). destruct (levC m0 l Hm HNl HLl) as (EUA & _).
  unfold StopSt. rewrite <- EUA.
  exact (lin3e23_end.stop_ok p c gA gB KAc k _ _ Hp HgA HgB HC (kStop_affL _ _ _ _)).
Qed.
Lemma FbK_val Fb0 : Z.of_N (FbK Fb0) = EvEK p (xqN kap kk) - 24 * L - 12 * zAi kk - 1976 * a - 588 /\ (4100 <= FbK Fb0)%N.
Proof.
  pose proof (Skk m0 l Hm HNl HLl) as ES. pose proof (kOf_ge2 m0 l Hm HNl HLl) as K2.
  assert (Hk : (kk < k)%nat) by lia.
  pose proof (FbZ_val m0 l Hm HNl HLl kk Hk) as EF. destruct (good_S m0 l Hm HNl HLl kk Hk) as [G1 G2].
  assert (EQ : FbK Fb0 = Z.to_N (FbZ p c K kap gA gB kk)).
  { replace (k - k0)%nat with (S (kk - k0)) by lia. cbn [FbQ]. replace (k0 + (kk - k0))%nat with kk by lia. reflexivity. }
  rewrite EQ. split; [|exact G1]. rewrite Z2N.id; [exact EF|]. lia.
Qed.
End Ctr.
