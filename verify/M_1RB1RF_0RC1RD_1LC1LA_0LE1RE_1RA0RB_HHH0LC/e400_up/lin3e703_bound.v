From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e115_p10 lin3e26_step lin3e35_hcr lin3e36_yz lin3e32_scal lin3e222_guard.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem expanded_fifth ka (Hk:(3<=ka)%nat) u : 0 <= u -> D0K ka + 4 * reOf (crK ka) (reOf (crK ka) (256 * u + crK ka)) <= 20*m4K ka -> 2 * YzFK ka u <= m5K ka.
Proof.
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc. pose proof (Av_pos (PK ka)) as HA.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof (Br_le ka Hk) as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (Ht0 : 0 <= t) by (unfold t; rewrite !reOf_val; lia).
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Ha : 1 <= a) by (unfold a; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)); lia).
  assert (H4 : 4 * t + 1 <= 20*a) by lia.
  assert (Hat : a * (4 * t + 1) <= a * (20*a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (a * (4*t+1)) with (a*(4*t)+a) in Hat by ring. replace (a*(20*a)) with (20*(a*a)) in Hat by ring.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring. lia.
Qed.
Theorem extended_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 D0K ka + 4*remT ka (i+6) (S (S j))<=20*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 childOK ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W. unfold cycleGap in W.
 assert (E:expOK i j) by (unfold expOK,valOKh in *;lia).
 destruct (remT_range ka K i j J E C) as (U & _).
 set (x:=remT ka i j) in *.
 assert (T:0<=x) by lia.
 set (cr:=crK ka).
 assert (A:remT ka (i+2) (S j)=reOf cr x) by (symmetry;apply (remT_re ka K i j J E)).
 assert (B:remT ka (i+4) (S j)=reOf cr (256*x+cr)).
 { replace (i+4)%nat with (i+2+2)%nat by lia. unfold cr,x.
   rewrite (remT_f ka K i j J E). symmetry. apply (remT_re ka K);[exact J|unfold expOK in *;lia]. }
 assert (L:remT ka (i+6) (S (S j))=reOf cr (remT ka (i+4) (S j))).
 { replace (i+6)%nat with (i+4+2)%nat by lia.
   symmetry. apply (remT_re ka K);[lia|unfold expOK in *;lia]. }
 assert (Y:childTest ka (i+6) (S (S j)) w=YzFK ka x).
 { unfold childTest. rewrite W,L,B,A. reflexivity. }
 rewrite L,B in H.
 unfold childOK. cbv zeta. rewrite Y.
 pose proof (Yz0_K ka K x T) as N0.
 split;[exact N0|]. split;[exact (expanded_fifth ka K x T H)|].
 rewrite <-Y. unfold childTest. rewrite W,L.
 apply (yz1_win ka K).
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - rewrite <-Y in N0. unfold childTest in N0. rewrite W,L in N0. exact N0.
Qed.
