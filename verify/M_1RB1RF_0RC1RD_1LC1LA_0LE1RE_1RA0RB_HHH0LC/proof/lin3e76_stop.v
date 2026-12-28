From L3 Require Import d27_to_d36_late e22_to_e57_ev e25_to_e67_next e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e72_climb_to_climb e72_to_e76_num
 e74_to_e76_ev e74_to_e91_irr.
From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e55_off.
Import lin3r_rules lin3e23_body lin3e23_seq lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e55_chk.
Import lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e70_chk lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr lin3e55_chk lin3e72_num
 lin3e76_num.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
#[local] Set Default Proof Using "All".
Section StopE.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation u := (4 ^ Z.of_nat (lp l - 1)).
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation h1 := (Z.to_N (aF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) - 2)).
Lemma HNe : NumL l. Proof using HR. exact (proj1 (proj2 HR)). Qed.
Lemma HLe : LockedL m0 l. Proof using HR. exact (proj1 (proj2 (proj2 HR))). Qed.
Definition oE (Fb : N) : EvOut :=
  mkOut (eE p c k gA gB) (st1E p c k gA gB) (aF M2 (p - 1) G1) (gF M2 (p - 1) G1 Fb) (e2E p c k gA gB) (st3E p c k gA gB h1) (st2E p c k gA gB).
Theorem even_out_val Fb : FbReal m0 l Fb ->
  oe (oE Fb) = z /\ ost1 (oE Fb) = 16 * z - 282 * Lm + 2070 * a + 502 /\
  oa1 (oE Fb) = EV1 + 16 * z + 104 * Lm + 2208 * a + 682 /\
  og1 (oE Fb) = Z.of_N Fb - EV1 - 6 * Z.of_nat p - 20 /\
  15 * og1 (oE Fb) = 57600 * (u * u) + 10690560 * (u * Fk) - 1830 * u + 16704 * Fk - 6060 * a - 1944 /\
  oe2 (oE Fb) = - 16 * z - 102 * Lm - 2426 * a - 736 /\
  ost3 (oE Fb) = EV1 - 48 * z - 310 * Lm - 7082 * a - 2156 /\
  ost2 (oE Fb) = 64 * z + 24 * Lm + 8934 * a + 2602 /\
  mRzF p (oe (oE Fb)) = 24 * Lm - 2070 * a - 595 - 15 * z /\
  Z.of_N (G1F p (ost1 (oE Fb))) = 16 * z + 102 * Lm + 2070 * a + 622 /\
  Z.of_N (G1F p (ost2 (oE Fb))) = 64 * z + 408 * Lm + 8934 * a + 2722 /\
  Z.of_N (Fb2F p (ost3 (oE Fb))) = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124 /\
  YF M2 p (G1F p (ost2 (oE Fb))) (Fb2F p (ost3 (oE Fb))) = EV2 - EV1 + 48 * z + 312 * Lm + 6944 * a + 2128 /\
  15 * EV1 = 4096 * (u * u) - 11403264 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76 /\
  15 * EV2 = 65536 * (u * u) - 182452224 * (u * Fk) - 1505280 * (u * a) - 489216 * u - 76 /\
  15 * z = - 22272 * Fk - 120 * u - 2310 * a - 678 /\ 3 * Lm + 1 = 4 * u /\ u = 768 * (a * Fk) + 256 * Fk.
Proof.
  intro HF. pose proof HNe as HN. pose proof HLe as HL.
  destruct (numE m0 l Hm He HN HL) as (M1 & _ & M3 & _ & M5 & M6 & EG & _).
  destruct (eE_val m0 l Hm He HN HL) as [EE _]. destruct (st1_val m0 l Hm He HN HL) as [S1 EG1].
  destruct (h1_ok m0 l Hm He HN HL) as (_ & EFb & _). pose proof (a1_val m0 l Hm He HN HL) as EA.
  destruct (factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & A3 & V1 & V2).
  destruct (atoms m0 l Hm He HN HL) as (_ & _ & _ & _ & A5 & A6 & _).
  unfold oE. cbn [oe ost1 oa1 og1 oe2 ost3 ost2].
  split; [exact EE|]. split; [exact S1|]. split; [exact EA|]. split; [exact (g1_val m0 l Hm He HN HL Fb)|].
  split; [exact (g1_15 m0 l Hm He HN HL Fb HF)|]. split; [exact M3|].
  split; [rewrite M5, EA; (clear - A21 A3 A5 A6 EA EE EG La Pa V1;lia)|]. split; [exact M6|]. split; [exact M1|]. split; [exact EG1|]. split; [exact EG|].
  split; [rewrite <- FbT_eq; exact EFb|].
  split; [rewrite <- FbT_eq; exact (proj1 (Y_val m0 l Hm He HN HL _ EFb))|].
  split; [exact (EV1_15 m0 l Hm He HN HL)|]. split; [exact (EV2_15 m0 l Hm He HN HL)|]. split; [exact A6|]. split; [exact A3 | exact A5].
Qed.
Theorem stop_even_real Fb R : FbReal m0 l Fb -> Fin R ->
  StopSt l Fb R -[tm]->+ EvEndZ p k gA gB KAc (oE Fb) R.
Proof.
  intros HF HFin. pose proof HNe as HN. pose proof HLe as HL.
  destruct HR as ((HKA & HKB & MA & MB & _) & _ & _ & HNA).
  pose proof (evenE m0 l Hm He HN HL Fb HNA HF) as HE.
  pose proof (evenChk_ok p c k gA gB Fb (lNA l) 0 (WR m0) KAc KBc (oE Fb) R HE HKA HKB MA (MB (Z.to_nat 0)) HFin) as X.
  destruct (levC m0 l ltac:(lia) HN HL) as (EUA & _).
  unfold StopSt. rewrite <- EUA. exact X.
Qed.
Variable k0 : nat.
Hypothesis Hk0 : (k0 < kOf l)%nat.
Local Notation FbK Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) k0 Fb0 (kOf l - k0)).
Local Notation RSK Fb0 R0 := (RS (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) (xqN (m0 + 2)) k0 Fb0 R0 (kOf l - k0)).
Lemma FbK_real Fb0 : FbReal m0 l (FbK Fb0).
Proof. exact (proj1 (FbK_val m0 l ltac:(lia) HR k0 Hk0 Fb0)). Qed.
Theorem stop_even_ctr jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->+ EvEndZ p k gA gB KAc (oE (FbK Fb0)) (RSK Fb0 R0).
Proof.
  intros HW HF HG. eapply evstep_progress_trans; [exact (stop_real m0 l ltac:(lia) HR k0 Hk0 jw j0 Fb0 R0 HW HF HG)|].
  apply stop_even_real; [apply FbK_real | apply lin3e25_body.Fin_RS; exact HF].
Qed.
End StopE.
#[local] Unset Default Proof Using.
Section SeqE.
Variable n : nat.
Hypothesis Ho : Nat.odd n = true.
Lemma n_ev : (2 <= S n)%nat /\ Nat.even (S n) = true.
Proof using Ho. split; [destruct n; [discriminate | lia]|]. rewrite Nat.even_succ. exact Ho. Qed.
End SeqE.
