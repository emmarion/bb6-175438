From L3 Require lin3e16_chk.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d16_seeds lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e69_easy lin3e69_seq lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e70_chk lin3e70_step lin3e70_real lin3e71_step lin3e72_lev lin3e72_run lin3e70_next lin3e72_num lin3e72_climb lin3e84_even lin3e76_num.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation F := (FF (2 * lp l + 4)).
Theorem pref_short t : F <= t ->
  evT p c k gA gB (WE m0) (Z.to_N t) = true /\ roomE p c k gA gB (Z.to_N t) = true.
Proof.
  intro Ht. destruct (factsE m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  pose proof (EV_bds m0 l Hm He HN HL) as (_ & _ & _ & EVhi).
  pose proof (atoms m0 l Hm He HN HL) as (_ & Qeq & _).
  assert (EVsharp : 15 * EvEF M2 p (G2E p c k gA gB) <= 4096 * 16 ^ Z.of_nat p) by lia.
  destruct (aE_val m0 l Hm He HN HL) as (_ & ELf & ECo & EDb).
  destruct (statsE m0 p Hm (lev_p m0 l ltac:(lia) HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & _).
  assert (EH : Z.of_N (Z.to_N t - 2) = t - 2) by lia.
  assert (H0 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N (Z.to_N t - 2)).
  { rewrite EH. lia. }
  pose proof (FbT_val m0 l Hm He HN HL _ H0) as EFb. rewrite EH in EFb.
  assert (H41 : (4100 <= FbT p c k gA gB (Z.to_N t - 2))%N) by lia.
  assert (EU : lin3e16_chk.U16c (2 * p + 4) 4 = 8 * LN_ (2 * p + 4) - 6 * Z.of_nat p - 12).
  { rewrite U16c_k by lia. rewrite A10. lia. }
  split.
  - unfold evT, WE. cbn [ek0 ej1 ejw]. apply and4.
    + apply N.leb_le. lia.
    + exact (bevE m0 l Hm He HN HL _ H0).
    + exact (offAllE m0 l Hm He HN HL _ H41).
    + unfold ovfB. apply Z.leb_le. rewrite ELf, ECo, EFb. lia.
  - unfold roomE, gsE, gF. rewrite ELf, ECo, EFb, EDb, EU. change (Z.of_nat 4) with 4.
    set (L2 := LN_ (2 * p + 4)) in *. clearbody L2.
    apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.
End Real.
Section Even.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1Z (lp l) (lc l) (kOf l) (lgA l) (lgB l) ++ map N.to_nat (lTkA l)).
Theorem pre_short (t : Z) : F <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (Z.to_N t) (t - tAzE l + eAz (S m0)).
Proof.
  intro Ht. pose proof HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (pref_short m0 l Hm He HN HL t Ht) as [HT HRm].
  pose proof (evC_real m0 l Hm He HR) as HC0. pose proof (chC_all m0 l Hm He HN HL) as HCh.
  pose proof (tA_lbE m0 l Hm He HN HL) as HtA. pose proof (lock_even m0 l Hm He HR) as HLk.
  pose proof (LN_allE l) as LN. apply Z.eqb_eq in LN.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  assert (HF0 : 0 <= F * F) by nia.
  assert (HF1 : 1 <= F) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  intros G X HX.
  destruct (pre_childE p c kk gA gB (lNA l) 0 (WE m0) KAc KBc HKA HKB MA (MB O) (Z.to_N t) G X HC0 HT HCh HRm HX)
    as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
  rewrite (Qn_pk m0 p Ep) in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [|split].
  - rewrite Z2N.id in Eg by lia. lia.
  - rewrite Z2N.id by lia. lia.
  - rewrite <- !app_assoc. exact Rn.
Qed.
End Even.
