From L3 Require lin3e11_inv lin3e34_tr lin3e530_ledger lin3e544_head lin3e545_layout lin3e552_scan lin3e552_start.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e545_layout lin3e544_head.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR.
From L3 Require Import lin3e544_head lin3e552_scan lin3e552_start.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma read_record P l k r u rs G a b t :
 recorded P l k r u (lvOf P (rs,G,a,b)::t) ->
 rs=ledger l k r u (length rs) /\ length rs<=u /\ u<=2*length rs+spare a.
Proof.
 intros (us & U & i & j & s & Eq & F & X).
 change ((gapsOf P rs++[G],a,b)::t=(gapsOf P us++[U],i,j)::s) in Eq.
 injection Eq as L -> -> _.
 apply (f_equal (@removelast N)) in L. rewrite !removelast_last in L.
 symmetry in L. pose proof (uniquely_read _ _ _ F L). subst us. exact X.
Qed.
Lemma drop_solid P r rs :
 solid P (newL P r rs) -> solid P (removelast (newL P r rs)).
Proof.
 generalize (newL P r rs). intros [|a t] H;[constructor|].
 unfold solid in *. assert (J:a::t<>[]) by discriminate. rewrite (app_removelast_last 0%Z J) in H.
 apply Forall_app in H. exact (proj1 H).
Qed.
Theorem keep_record P l k r u z w :
 (2<=l)%Z -> recorded P l k r u z ->
 observed P (inputAt l k r u) z w -> recorded P l k r (S u) w.
Proof.
 intros L A V. destruct V as [G a|f rs G b t F g c v D B|f rs G g b t F c v D B].
 - destruct A as (rs & G0 & a0 & b & t & E & _). discriminate.
 - destruct (read_record _ _ _ _ _ _ _ _ _ _ A) as (Y & H & U).
   pose proof (proj2 (budget_solid _ _ _ B)) as X. rewrite D in X.
   exists (newL P (inputAt l k r u) rs),F,(Some g),c,v.
   split;[reflexivity|]. split;[exact X|]. rewrite more. split.
   + pose proof (rewrite_ledger l k r L u (length rs) P H) as J. rewrite <-Y in J. exact J.
   + cbn [spare] in *. lia.
 - destruct (read_record _ _ _ _ _ _ _ _ _ _ A) as (Y & H & U).
   pose proof (proj2 (budget_solid _ _ _ B)) as X. rewrite D in X.
   exists (removelast (newL P (inputAt l k r u) rs)),F,(@None N),c,v.
   split;[reflexivity|]. split;[apply drop_solid;exact X|]. rewrite same. split.
   + pose proof (drop_ledger l k r L u (length rs) P H) as J. rewrite <-Y in J. exact J.
   + cbn [spare] in *. lia.
Qed.
