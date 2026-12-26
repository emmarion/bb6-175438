From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e39_link.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e257_jump lin3e287_orbit lin3e257_gate lin3e27_geo lin3e243_affine lin3e244_cap lin3e40_l3.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma affine_value d r i :
 LvD d -> vL (dlam d) (dkap d) (affineAt d r i)=
 dlam d^Z.of_nat i*vL (dlam d) (dkap d) r.
Proof.
 intro D. induction i as [|i IH].
 - rewrite affine_zero by exact D. now rewrite Z.pow_0_r,Z.mul_1_l.
 - rewrite affine_next_i by exact D. unfold scaleR.
   rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma scale_room l k M n x :
 4<=l -> 0<=vL l k x ->
 l^Z.of_nat n*(l*vL l k x)<=vL l k M ->
 capL l (vL l k M) (vL l k x) n.
Proof.
 intros L P H. unfold capL.
 eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact H]].
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.le_trans with ((l*l)^Z.of_nat n*vL l k x).
 2:{ apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;nia|nia]. }
 apply Z.mul_le_mono_nonneg_r;[exact P|].
 apply Z.pow_le_mono_l. unfold muL. split;nia.
Qed.
Local Opaque kap3K kapT lamT vL.
Lemma middle_room ka a j w u i n :
 (3<=ka)%nat -> 0<=vL lam3 (kap3K ka) u ->
 shift3 ka (n+i) (scG lam3 (kap3K ka) u)<=M3K ka ->
 roomR (d3K ka a j w) (affineAt (d3K ka a j w) u i) n.
Proof.
 intros K V B. set (d:=d3K ka a j w).
 pose proof (proj1 (tow3_K ka a j w K)) as D.
 pose proof (affine_value d u i D) as T.
 pose proof (vL_mono' lam3 lam3_ge (kap3K ka) _ _ B) as H.
 rewrite shift_add in H.
 replace (shift3 ka i (scG lam3 (kap3K ka) u)) with
    (scG lam3 (kap3K ka) (shift3 ka i u)) in H by (unfold shift3;rewrite <-Nat.iter_succ_r;reflexivity).
 rewrite vL_scG in H.
 pose proof (shift_add ka 0 i u) as E. rewrite Nat.add_0_r in E.
 change (vL lam3 (kap3K ka) (shift3 ka i u)=lam3^Z.of_nat i*vL lam3 (kap3K ka) u) in E.
 unfold roomR,d in *. cbn [d3K dlam dkap dM] in T |- *.
 rewrite <-lam3_T,<-kap3K_T in T |- *.
 rewrite E,<-T in H.
 assert (L:4<=lam3) by (vm_compute;discriminate).
 apply (scale_room lam3 (kap3K ka) (M3K ka) n (affineAt (d3K ka a j w) u i) L).
 - rewrite T. apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact V].
 - exact H.
Qed.
