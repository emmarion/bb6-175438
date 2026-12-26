From BusyCoq Require TM.
From L3 Require lin3e11_inv lin3e20_zone lin3e221_loop lin3e257_budget lin3e257_measured lin3e259_index lin3e263_scheme lin3e283_age lin3e316_place lin3e323_base lin3e323_land lin3e323_place lin3e323_relay lin3e374_dates lin3e41_tow lin3e443_wide lin3e445_root lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e11_inv lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e316_place lin3e257_budget lin3e221_loop lin3e257_measured lin3e323_land lin3e323_place lin3e283_age lin3e263_scheme lin3e259_index lin3e323_base lin3e323_relay lin3e443_wide lin3e374_dates lin3e445_root.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma terminal_row z Q s :
 dated (source z) Q (brief s) -> clockAt Q=0 ->
 exists xs G,s=(xs,G,None,None).
Proof.
 intros [_ [E _]] C. rewrite C in E. destruct s as [[[xs G] [g|]] [f|]];try discriminate.
 exists xs,G. reflexivity.
Qed.
Local Opaque lin3e227_relay.balanceAt.
Definition root_price ka irr v A Q j :=
 place_guard (lowD ka v) (remB ka irr A Q) j.
Theorem root_repeat n irr l v A Q b c j :
 2<=A -> 0<j<=b -> root_budget n irr A Q -> root_price (level n) irr v A Q j ->
 RootBoth n irr l v A Q b c ->
 exists dst,c -[tm]->+ dst /\ RootBoth n irr l v A (Q+1) j dst.
Proof.
 intros B [P J] U [[Z|Fit] Toll] (Rt & H & R);[lia|].
 unfold ready_prefix in H. destruct H as (xs & tail & Len & V & F & Eq).
 set (ka:=level n) in *. set (d:=lowD ka v) in *. set (r:=remB ka irr A Q) in *.
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d r xs j P V F) as [A0 B0]. fold ys in A0,B0.
 rewrite <-Y in Fit,Toll.
 destruct (bottom_place ka v ys r ltac:(unfold ka,level;lia) A0 B0 Fit Toll)
   as (W & L & Next & Act).
 set (suffix:=trailRuns (gapsOf (dP d) (skipn j xs)) tail).
 assert (E:Rt=runsZ (dP d) (bare (dP d) ys) suffix).
 { rewrite Eq. unfold bare,suffix,ys. cbn [runsZ runsA runsB].
   rewrite <-split_trail. unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity. }
 rewrite E in R.
 refine (root_action n irr l v A Q c suffix (bare (dP d) ys) (paid_zone d r ys) j B U R Act _).
 unfold ready_prefix. exists (fresh_prefix d r ys). unfold paid_zone. cbn [runsZ].
 rewrite split_trail. eexists. exact (conj (eq_trans L Y) (conj W (conj Next eq_refl))).
Qed.
