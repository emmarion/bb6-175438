From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e39_cyc lin3e27_geo lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e257_counts lin3e258_forecast lin3e259_shape lin3e283_scheme lin3e263_age lin3e259_index lin3e258_scale lin3e259_linked lin3e283_age lin3e313_peel lin3e302_rise lin3e302_pure lin3e290_advance.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque factor kapLv vL muL lamNext.
Theorem weight_product d e s r u :
 LvD d -> ChD d e -> InvLd d s -> Firstd d r (rsOf s) ->
 betweenD d e s u -> phaseR (brief s)=0%nat ->
 let n:=List.length (rsOf s) in let l:=dlam d in
 (lamNext l*l^Z.of_nat n)*vL (dlam e) (dkap e) u=
 factor (dP d) l*muL l^Z.of_nat (n-1)*vL l (dkap d) r.
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];try solve [intros _ _ _ _ _ H;discriminate].
 intros D [_ [L [C _]]] H F B _.
 destruct (zero_link d e rs G u B) as [Ne T].
 pose proof (link_weight d e rs G u T) as A. cbv zeta in A.
 pose proof (proj1 (proj2 D)) as Pos.
 pose proof (geometry (dlam d) (dkap d) r rs Ne (proj1 (proj2 (proj2 (proj1 H))))
   (lin3e39_cyc.first_hd _ _ _ _ _ r rs Ne F)) as Law.
 cbv zeta. rewrite L,C,<-kapLv_unf.
 change (rsOf (rs,G,None,None)) with rs.
 rewrite (Z.mul_comm (lamNext _) (_^_)). rewrite <-Z.mul_assoc,A.
   rewrite Z.mul_assoc. rewrite (Z.mul_comm (_^_) (factor _ _)),<-Z.mul_assoc,Law. ring.
Qed.
Theorem zero_product d f ds s t z Q r top :
 let n:=countAt (source z) Q in let l:=dlam d in
 TowD (d::f::ds) -> fixedClass d -> TInv (d::f::ds) (s::t) ->
 Firstd d r (rsOf s) -> scheduled (d::f::ds) (s::t) z Q top -> clockAt Q=O ->
 (lamNext l*l^Z.of_nat n)*vL (dlam f) (dkap f) (next_cash d z Q r)=
 factor (dP d) l*muL l^Z.of_nat (n-1)*vL l (dkap d) r.
Proof.
 intros n l D K T R [B X] Z0. destruct t as [|hi t];[contradiction|].
 pose proof (proj1 (proj2 D)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
 pose proof (linked_summary d f s u r (proj1 D) K (proj1 Init) R) as E.
 destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E.
 pose proof (weight_product d f s r u (proj1 D) Ch (proj1 T) R (proj1 Init)
   (eq_trans (proj1 (proj2 B)) Z0)) as A.
 cbv zeta in A. rewrite M in A. unfold next_cash. rewrite (proj2 E). exact A.
Qed.
