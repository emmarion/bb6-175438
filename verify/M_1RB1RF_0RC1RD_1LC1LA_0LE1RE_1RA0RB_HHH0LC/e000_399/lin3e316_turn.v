From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_place lin3e316_blocks lin3e299_pay lin3e228_loop lin3e223_cycle lin3e227_relay lin3e255_base lin3e255_tick lin3e221_loop lin3e316_relay lin3e316_truncate.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition changed e u st j es ts Rt :=
 runsZ (dP e) [lvOf (dP e) (front_row e u j)] (behind e es st ts j Rt).
Theorem truncate_turn n N k i t l Rt a b v tail s ss e es st ts c look u j :
 let ka:=level n in let d:=root ka a b v in let ds:=d::tail in let low:=s::ss in let r:=balanceAt ka i t in
 length ss=length tail -> TowD (ds++e::es) -> wide e -> Firstd e u (rsOf st) ->
 full_payment ds low r (dP e) u -> j<=length (rsOf st) -> place_guard e u j ->
 window ka i t look -> 2*fourMore k<=N -> TowerAt n N k i t l Rt (ds++e::es) (low++st::ts) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l (changed e u st j es ts Rt)
   ds (reset_rows ds low r) dst.
Proof.
 intros ka d ds low r Len D W F Pay J Guard Win Count T.
 destruct (truncate_data ds low e st es ts (f_equal S Len) D (proj1 T)) as (L & _ & Lev & A).
 pose proof (truncate_tower n N k i t l Rt d tail s ss e es st ts c eq_refl Len D T) as Z0.
 rewrite (split_zone e es st ts j Rt) in Z0.
 exact (reply_step n N k i t l (behind e es st ts j Rt) a b v tail s ss c look (dP e) u
    (incoming_zone e st j) [lvOf (dP e) (front_row e u j)] L (f_equal S Len)
    (prefix_action e st u j Lev W A F J Guard) Pay Win Count Z0).
Qed.
