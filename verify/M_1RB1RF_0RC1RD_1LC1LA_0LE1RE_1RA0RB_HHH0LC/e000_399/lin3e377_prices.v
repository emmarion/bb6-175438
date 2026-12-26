From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e359_return lin3e213_train lin3e116_abs lin3e371_end lin3e213_contact lin3e242_limit lin3e242_fall.
Import ListNotations.
From L3 Require Import lin3e377_exit lin3e214_end lin3e98_frz0 lin3e107_cfold lin3e136_gap lin3e240_count lin3e240_finish lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition farArg (frozen:bool) p g := if frozen then g-Nfz p else g.
Local Open Scope Z_scope.
Definition trainPolynomial p I :=
 (15*p4 p*(I+2)-8*p4 p*p4 p-22)/15.
Lemma trainPolynomial_eq p I : trainPolynomial p I=trv p I.
Proof.
 unfold trainPolynomial. rewrite <- trv_formula,Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Definition returnedMass (frozen:bool) q p d B :=
 let e:=endSize frozen q p in
 let I:=value q d in
 if frozen then
   Z.of_nat B + 8*Z.of_nat (Lp p) + 4*Z.of_nat p + 18
    + (16*trainPolynomial p (wakeV q p I)+16) + p4 (S e)-4*Z.of_nat e-4
 else
   Z.of_nat B + (8*(p4 p-1)+12*Z.of_nat p)/3 + 10
    + dvValue (p+q)%nat (trainPolynomial p I) + p4 (S e)-4*Z.of_nat e-3.
Definition remainingFar (frozen:bool) q p d f :=
 let e:=endSize frozen q p in
 let I:=value q d in
 let V:=if frozen then 16*trainPolynomial p (wakeV q p I)+16
         else dvValue (p+q)%nat (trainPolynomial p I) in
 Z.of_nat f-debtR e V.
Lemma mass_frozen p :
 Z.of_nat (length (fzBL p (Nfz p)))=8*Z.of_nat (Lp p)+4*Z.of_nat p+18.
Proof.
 pose proof (frz_room0 p) as H.
 unfold fzBL. rewrite !length_app,flat_len,!lpow_length.
 cbn [rl rtl length] in H |- *. lia.
Qed.
Lemma exact_mass frozen q p d B :
 returnToken frozen q p d B=returnedMass frozen q p d B.
Proof.
 destruct frozen.
 - unfold returnToken,returnedMass,credit4,endSize,ending4,trainValue4.
   rewrite trainPolynomial_eq,Nat2Z.inj_add,mass_frozen. ring.
 - unfold returnToken,returnedMass,endSize,endToken,endValue,trainOut.
   rewrite trainPolynomial_eq. pose proof (mass_formula p). lia.
Qed.
Lemma exact_far frozen q p d g :
 returnFar frozen q p d g=remainingFar frozen q p d (farArg frozen p g).
Proof.
 destruct frozen.
 - unfold returnFar,remainingFar,farArg,endSize,rest4,gdead,ending4,trainValue4,debtR.
   rewrite trainPolynomial_eq. ring.
 - unfold returnFar,remainingFar,endSize,endValue,trainOut,farArg. rewrite trainPolynomial_eq. reflexivity.
Qed.
