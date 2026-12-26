From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_cyc lin3e39_inst lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e302_pure lin3e302_rise lin3e38_up lin3e257_forget lin3e257_budget lin3e416_bits lin3e290_advance.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition weight d r := vL (dlam d) (dkap d) r.
Definition transfer_cost b n := b*Z.of_nat n + 2*b.
Local Opaque vL factor muL lamNext.
Lemma exact_transfer d e s r u :
 let l:=dlam d in let n:=length (rsOf s) in
 ChD d e -> InvLd d s -> Firstd d r (rsOf s) ->
 betweenD d e s u -> phaseR (brief s)=0%nat ->
 l^Z.of_nat n*lamNext l*weight e u=
    factor (dP d) l*muL l^Z.of_nat (n-1)*weight d r.
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];try solve [intros;discriminate].
 intros l n [_ [L [C _]]] H F B _.
 destruct (zero_link d e rs G u B) as [Ne T].
 pose proof (link_weight d e rs G u T) as A. cbv zeta in A.
 pose proof (geometry (dlam d) (dkap d) r rs Ne (proj1 (proj2 (proj2 (proj1 H))))
   (lin3e39_cyc.first_hd _ _ _ _ _ r rs Ne F)) as Law.
 unfold weight,l,n. rewrite L,C,<-kapLv_unf.
 change (rsOf (rs,G,None,None)) with rs.
 rewrite <-Z.mul_assoc,A,Z.mul_assoc,(Z.mul_comm (_^_) (factor _ _)),<-Z.mul_assoc,Law.
 ring.
Qed.
Theorem digit_pass d e s r u b k :
 let n:=length (rsOf s) in
 ChD d e -> InvLd d s -> Firstd d r (rsOf s) ->
 betweenD d e s u -> phaseR (brief s)=0%nat ->
 valuation (dlam d) b -> valuation (dlam e) (2*b) ->
 0<=k -> (2^(transfer_cost b n+k)|weight d r) -> (2^k|weight e u).
Proof.
 intros n J H F B P V W K X.
 pose proof (exact_transfer _ _ _ _ _ J H F B P) as Eq.
 rewrite (proj1 (proj2 J)) in W.
 refine (remove_cost _ _ _ _ k (product_cost _ _ _ _
    (power_cost _ _ (Z.of_nat n) V ltac:(lia)) W) K _ Eq).
 apply Z.divide_mul_r. exact X.
Qed.
