From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e27_geo lin3e39_link lin3e39_cyc lin3e39_inst lin3e41_tow lin3e229_last lin3e257_exit.
Import ListNotations.
From L3 Require Import lin3e302_pure lin3e290_advance lin3e257_forget lin3e257_budget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upward P l n V :=
 factor P l * muL l^Z.of_nat (n-1)*V /
 (lamNext l * l^Z.of_nat n).
Lemma geometry l k r rs :
 rs<>[] -> GeoL l k rs -> r=l*hd 0 rs+k ->
 l^Z.of_nat (length rs)*vL l k (last rs 0)=
 muL l^Z.of_nat (length rs-1)*vL l k r.
Proof.
 destruct rs as [|a rs];[congruence|]. intros _ H ->.
 change (hd 0 (a::rs)) with a. change (l*a+k) with (scG l k a). rewrite vL_scG.
 cbn [length]. replace (S (length rs)-1)%nat with (length rs) by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 rewrite <-Z.mul_assoc,geo_last by exact H. ring.
Qed.
Local Opaque factor kapLv vL muL lamNext.
Theorem first_weight d e s r u :
 LvD d -> ChD d e -> InvLd d s -> Firstd d r (rsOf s) ->
 betweenD d e s u -> phaseR (brief s)=0%nat ->
 vL (dlam e) (dkap e) u=upward (dP d) (dlam d) (length (rsOf s)) (vL (dlam d) (dkap d) r).
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];try solve [intros _ _ _ _ _ H;discriminate].
 intros D [_ [L [C _]]] H F B _.
 destruct (zero_link d e rs G u B) as [Ne T].
 pose proof (link_weight d e rs G u T) as A. cbv zeta in A.
 pose proof (proj1 (proj2 D)) as Pos.
 pose proof (geometry (dlam d) (dkap d) r rs Ne (proj1 (proj2 (proj2 (proj1 H))))
   (lin3e39_cyc.first_hd _ _ _ _ _ r rs Ne F)) as Law.
 rewrite L,C,<-kapLv_unf.
 change (rsOf (rs,G,None,None)) with rs.
 symmetry. unfold upward. apply exact_quotient.
 - pose proof (lamNext_ge _ Pos). pose proof (Z.pow_pos_nonneg (dlam d) (Z.of_nat (length rs)) ltac:(lia) ltac:(lia)). nia.
 - rewrite (Z.mul_comm (lamNext _) (_^_)). rewrite <-Z.mul_assoc,A.
   rewrite Z.mul_assoc. rewrite (Z.mul_comm (_^_) (factor _ _)),<-Z.mul_assoc,Law. ring.
Qed.
