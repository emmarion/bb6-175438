From L3 Require lin3d18_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_comp lin3d27_death.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e224_cross lin3e230_fire lin3e213_contact lin3e213_train lin3e218_limit lin3e218_zero lin3e218_return lin3e218_pair lin3e219_value lin3e203_parent lin3e221_partial lin3e221_loop lin3e225_five lin3e225_path lin3e225_resume lin3e226_train lin3e226_descent lin3e226_space lin3e233_middle lin3e233_train lin3e233_pass lin3e234_scale lin3e234_down lin3e136_gap lin3e203_ret lin3e201_apply lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_spend q V g : (0<=V)%Z -> remains q V g<=g.
Proof.
 intro H. pose proof (four_pos (S q)). unfold remains,gdead. lia.
Qed.
Lemma second_spend n nn a v g h : ready_pair n nn a v g h ->
 lin3e225_five.backGap n a v g h<=h.
Proof.
 intros (F & J & G & B & _).
 set (ka:=S (S n)+2) in *.
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G B) as (rho & k & H & _).
 pose proof (strong_credit ka a v rho k (sizeV (t0 n)) g K H) as M.
 change (4*p4 (depth n)<=credit (depth n) (outputV n a v g))%Z in M.
 pose proof (base_range (width0 (depth n))). pose proof (four_pos (depth n)).
 unfold lin3e225_five.backGap,residue0,free0. lia.
Qed.
Lemma child_spend q c : (0<=chargeChild q c)%Z.
Proof.
 unfold chargeChild. pose proof (lin3d27_death.Kd_nonneg q).
 assert (U:(0<=lin3d25_comp.Uout q)%Z)
    by (apply lin3d18_frame.UO_nonneg;[right;reflexivity|lia]). lia.
Qed.
Lemma exit_spend n D :
 let q:=qHigh (level n) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 (0<=exitCost (exitSize n) (trainResult q (childP n) (value q D)))%Z.
Proof.
 intros q H. pose proof (train_floor _ _ _ (parent_range n D H)) as R.
 fold q in R. pose proof (four_pos (S (exitSize n))). unfold exitCost. lia.
Qed.
Lemma third_spend n I b :
 lin3e233_middle.middle (third (level n)) I -> evenRemain n I b<=b.
Proof.
 intro M. pose proof (proj2 (train_scale n)) as F.
 pose proof (proj2 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 (third (level n)) (span3 n)) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z,z3;destruct F;lia)) as J.
 rewrite <-p4_eq in J. pose proof (base_range (even3 n)).
 cbv zeta in A. unfold evenRemain,evenValue. cbv zeta. fold z. assert (2<=z) by (unfold z,z3;lia). lia.
Qed.
Lemma spent (h rear x gap b:nat) (c e:Z) :
 h<=rear -> x<=h -> (0<=c)%Z -> (0<=e)%Z -> (Z.of_nat gap=Z.of_nat x-c)%Z ->
 (Z.of_nat b=Z.of_nat gap-e)%Z -> b<=rear.
Proof. lia. Qed.
