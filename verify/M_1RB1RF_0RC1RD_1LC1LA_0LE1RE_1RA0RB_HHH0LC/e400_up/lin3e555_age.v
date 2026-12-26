From L3 Require lin3e257_exit lin3e27_geo lin3e39_inst lin3e39_link lin3e508_dist lin3e508_size lin3e511_scale lin3e516_value lin3e522_origin lin3e523_paid lin3e530_ledger lin3e550_gain lin3e554_guard lin3e554_source lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e523_paid lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e550_gain lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e554_source lin3e523_paid lin3e554_guard lin3e511_scale lin3e522_origin lin3e508_size lin3e516_value lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent inputAt exitR.
Definition ageBase ka t := inputAt lam3 (kap3K ka) (initialUpper ka) t.
Definition ageValue ka t j := Nat.iter j (reG lam3 (kap3K ka)) (ageBase ka t).
Lemma age_mass ka t j :
 vL lam3 (kap3K ka) (ageValue ka t j)=
 muL lam3^Z.of_nat j*(lam3^Z.of_nat t*vL lam3 (kap3K ka) (initialUpper ka)).
Proof.
 induction j as [|j IH].
 - change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (scaled_mass _ _ _ _).
 - change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
   rewrite vL_reG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma age_at ka u j :
 (j<=u)%nat -> upperValue ka u j=ageValue ka (u-j) j.
Proof.
 intro J. pose proof (proj1 high_scale) as L.
 unfold upperValue,passAt,exitR,inputAt. rewrite scaled_mass.
 replace (muL lam3^Z.of_nat j*(lam3^Z.of_nat u*vL lam3 (kap3K ka) (initialUpper ka)))
   with (vL lam3 (kap3K ka) (ageValue ka (u-j) j)*lam3^Z.of_nat j).
 - rewrite Z.div_mul by (apply Z.pow_nonzero;lia).
   apply exact_quotient;[lia|]. unfold vL. ring.
 - rewrite age_mass. replace (lam3^Z.of_nat u) with
     (lam3^Z.of_nat (u-j)*lam3^Z.of_nat j) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   ring.
Qed.
Lemma weight_shift d :
 (1<=d)%nat -> weight (d+2) (d+2-1)=lam3*weight d (d-1).
Proof.
 intro D. unfold weight,factorY.
 replace (d+2-1)%nat with (2+(d-1))%nat by lia.
 replace (5+2*(d+2)-2)%nat with (4+(5+2*d-2))%nat by lia.
 replace (2*(10+4*(d+2))+5)%nat with (16+(2*(10+4*d)+5))%nat by lia.
 rewrite quad_plus, !Nat2Z.inj_add,!Z.pow_add_r by lia.
 replace lam3 with (muL lam2^2*1021^4*p4 16) by reflexivity.
 change (Z.of_nat 2) with 2. change (Z.of_nat 4) with 4. ring.
Qed.
Lemma variation_shift ka t :
 variation ka (2+2*S t)=lam3*variation ka (2+2*t).
Proof.
 unfold variation,bump. replace (2+2*S t)%nat with (2+2*t+2)%nat by lia.
 rewrite weight_shift by lia. ring.
Qed.
