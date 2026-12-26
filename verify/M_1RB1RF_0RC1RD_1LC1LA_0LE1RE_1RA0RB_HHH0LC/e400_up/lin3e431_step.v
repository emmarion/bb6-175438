From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e255_tick lin3e221_loop lin3e227_relay lin3e137_cnt lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e299_loose lin3e299_suffix lin3e228_loop lin3e223_cycle lin3e228_capacity lin3e228_free lin3e223_place lin3e299_pay lin3e369_relay lin3e369_depth lin3e431_pay lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem place_both n irr k i t l Rt a b e tail s rows c j P u :
 let ka:=level n in let ds:=root ka a b e::tail in
 let z:=[loose P u] in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 TowD ds -> RegA P -> (8*p4 (S P)<u<200*p4 (P+P))%Z ->
 last_payment ds (s::rows) (balanceAt ka i t) P u ->
 window ka i t j -> 2*fourMore k<=cntA (S n) irr ->
 TowerBoth n irr k i t l Rt ds (s::rows) c ->
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l (runsZ P z Rt) ds out dst.
Proof.
 intros ka ds z out D G Band E W J (T & Al & R).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_both _ _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (last_action _ _ _ _ _ _ _ G Band E) as (Size & Len & Act).
 destruct (Act D T (proj2 Al)) as (T' & (s' & t' & Eq & Head) & A).
 fold ds out in T',Len,Eq,A. rewrite Eq in T',Len,A |- *.
 change (TInv (root ka a b e::tail) (s'::t')) in T'.
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::rows) []) (zoneT ds (s'::t') z)).
 { intros x y _. exact (A (bigToken x y)). }
 destruct (relay_both n irr k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & Path & Q & Next).
 exists dst.
 split;[exact (progress_trans _ _ _ _ Path Q)|].
 split;[exact T'|]. split;[exact U|].
 unfold denZ. fold ka. change (P=ptop (upperP ka) ds) in Size.
 rewrite Size.
 rewrite <- (append_suffix ds (upperP ka) (s'::t') z Rt D eq_refl Len).
 exact Next.
Qed.
