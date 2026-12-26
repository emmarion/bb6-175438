From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e30_carry.
Import ListNotations.
From L3 Require Import lin3e299_suffix lin3e299_pay lin3e316_lift lin3e228_loop lin3e223_cycle lin3e228_capacity lin3e228_free lin3e223_place lin3e227_relay lin3e255_base lin3e255_tick lin3e221_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem reply_step n N k i t l Rt a b e tail s rows c j P u pre post :
 let ka:=level n in let ds:=root ka a b e::tail in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 TowD ds -> length (s::rows)=length ds ->
 (forall X, AscV P X u pre (Z.to_N X) post) ->
 full_payment ds (s::rows) (balanceAt ka i t) P u ->
 window ka i t j -> 2*fourMore k<=N ->
 TowerAt n N k i t l (runsZ P pre Rt) ds (s::rows) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l (runsZ P post Rt) ds out dst.
Proof.
 intros ka ds out D Len0 Act0 E W J (T & Al & R).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (round_trip _ _ _ _ _ _ _ pre post E Act0) as (Size & Len & Act).
 destruct (Act D T (proj2 Al)) as (T' & (s' & t' & Eq & Head) & A).
 fold ds out in T',Len,Eq,A. rewrite Eq in T',Len,A |- *.
 change (TInv (root ka a b e::tail) (s'::t')) in T'.
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::rows) pre) (zoneT ds (s'::t') post)).
 { intros x y _. exact (A (bigToken x y)). }
 unfold denZ in R. fold ka in R.
 change (P=ptop (upperP ka) ds) in Size.
 rewrite Size in R. rewrite <- (append_suffix ds (upperP ka) (s::rows) pre Rt D eq_refl Len0) in R.
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & Path & Q & Next).
 exists dst.
 split;[exact (progress_trans _ _ _ _ Path Q)|].
 split;[exact T'|]. split;[exact U|].
 unfold denZ. fold ka.
 rewrite Size.
 rewrite <- (append_suffix ds (upperP ka) (s'::t') post Rt D eq_refl Len).
 exact Next.
Qed.
