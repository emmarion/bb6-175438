From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e20_zone lin3e30_carry.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_place lin3e316_blocks lin3e299_suffix lin3e299_pay lin3e316_lift lin3e228_loop lin3e223_cycle lin3e228_capacity lin3e228_free lin3e223_place lin3e227_relay lin3e255_tick lin3e221_loop lin3e316_truncate lin3e316_turn lin3e369_depth lin3e369_relay lin3e137_cnt.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cut_both n irr k i t l Rt d ds s ss e es st ts c :
 let lower:=d::ds in let low:=s::ss in
 dP d=upperP (level n) -> length ss=length ds -> TowD (lower++e::es) ->
 TowerBoth n irr k i t l Rt (lower++e::es) (low++st::ts) c ->
 TowerBoth n irr k i t l (runsZ (dP e) (zoneT (e::es) (st::ts) []) Rt) lower low c.
Proof.
 intros lower low Size Len L [T [A R]].
 split;[exact (proj1 (proj2 (truncate_data lower low e st es ts (f_equal S Len) L T)))|].
 split;[exact A|]. unfold denZ in R |- *. rewrite <-Size in R |- *.
 unfold lower,low. rewrite <- (split_runs d ds s ss e es st ts Rt Len L). exact R.
Qed.
Theorem reply_both n irr k i t l Rt a b e tail s rows c j P u pre post :
 let ka:=level n in let ds:=root ka a b e::tail in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 TowD ds -> length (s::rows)=length ds ->
 (forall X, AscV P X u pre (Z.to_N X) post) ->
 full_payment ds (s::rows) (balanceAt ka i t) P u ->
 window ka i t j -> 2*fourMore k<=cntA (S n) irr ->
 TowerBoth n irr k i t l (runsZ P pre Rt) ds (s::rows) c ->
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l (runsZ P post Rt) ds out dst.
Proof.
 intros ka ds out D Len0 Act0 E W J (T & Al & R).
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
 destruct (relay_both n irr k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & Path & Q & Next).
 exists dst.
 split;[exact (progress_trans _ _ _ _ Path Q)|].
 split;[exact T'|]. split;[exact U|].
 unfold denZ. fold ka.
 rewrite Size.
 rewrite <- (append_suffix ds (upperP ka) (s'::t') post Rt D eq_refl Len).
 exact Next.
Qed.
Theorem truncate_both n irr k i t l Rt a b v tail s ss e es st ts c look u j :
 let ka:=level n in let d:=root ka a b v in let ds:=d::tail in let low:=s::ss in let r:=balanceAt ka i t in
 length ss=length tail -> TowD (ds++e::es) -> wide e -> Firstd e u (rsOf st) ->
 full_payment ds low r (dP e) u -> j<=length (rsOf st) -> place_guard e u j ->
 window ka i t look -> 2*fourMore k<=cntA (S n) irr -> TowerBoth n irr k i t l Rt (ds++e::es) (low++st::ts) c ->
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l (changed e u st j es ts Rt)
   ds (reset_rows ds low r) dst.
Proof.
 intros ka d ds low r Len D W F Pay J Guard Win Count T.
 destruct (truncate_data ds low e st es ts (f_equal S Len) D (proj1 T)) as (L & _ & Lev & A).
 pose proof (cut_both n irr k i t l Rt d tail s ss e es st ts c eq_refl Len D T) as Z0.
 rewrite (split_zone e es st ts j Rt) in Z0.
 exact (reply_both n irr k i t l (behind e es st ts j Rt) a b v tail s ss c look (dP e) u
    (incoming_zone e st j) [lvOf (dP e) (front_row e u j)] L (f_equal S Len)
    (prefix_action e st u j Lev W A F J Guard) Pay Win Count Z0).
Qed.
