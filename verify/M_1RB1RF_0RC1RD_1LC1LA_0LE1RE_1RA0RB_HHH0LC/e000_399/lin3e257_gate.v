From L3 Require lin3e229_hit lin3e229_last lin3e230_cost lin3e257_div lin3e257_exit lin3e27_geo lin3e28_cert lin3e34_tr lin3e38_up lin3e39_link lin3e41_tow lin3e8_arith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e229_last lin3e39_link lin3e27_geo lin3e8_arith lin3e34_tr lin3e38_up lin3e257_exit lin3e28_cert lin3e257_div lin3e229_hit lin3e230_cost.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lands d u g :=
 let P:=dP d in let x:=hitValue P u (Z.of_N g) in let E:=(2*S P+2)%nat in
 0<=x /\ 2*x<=5*4^Z.of_nat E /\
 winC E (dkc d) (djc d) (dkk d) (Z.to_N x mod 4^N.of_nat (S (djc d)))=true.
Definition enough d u g gf :=
 let P:=dP d in
 lands d u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Definition scaleR d := scG (dlam d) (dkap d).
Definition outR d := exitR (dlam d) (dkap d).
Definition roomR d r n :=
 muL (dlam d)^Z.of_nat n * vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat n * vL (dlam d) (dkap d) (dM d).
Lemma scalar_room d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 (roomR d r (length (rsOf s)) <-> outR d r (length (rsOf s)) <= dM d).
Proof.
 intros D (( _ & _ & G & _) & _) (_ & _ & H).
 change (GeoL (dlam d) (dkap d) (rsOf s)) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rsOf s with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct (rsOf s);[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ 0 _ r G B)) as T.
 assert (E:length (trR 0 r (map (gOut 0) (rsOf s)))=S (length (rsOf s)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR 0 r (map (gOut 0) (rsOf s))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E. injection E as E. rewrite <-E.
 unfold outR. rewrite <- (exit_value _ _ _ _ L T). unfold roomR.
 rewrite <- (geo_last _ _ _ _ T),<-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;lia).
 split;[apply (vL_mono _ L)|apply (vL_mono' _ L)].
Qed.
Local Opaque lin3e237_value.phi3 lin3e237_value.final3.
