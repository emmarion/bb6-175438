From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e41_tow lin3e521_scale lin3e549_bounds lin3e552_scan lin3e584_plan lin3e584_row lin3e606_gate lin3e612_all lin3e617_path lin3e619_place lin3e621_exit lin3e623_detail lin3e623_stop lin3e687_range lin3e688_clock lin3e688_law lin3e688_leaf lin3e689_next lin3e91_chain lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan lin3e91_chain lin3e606_gate lin3e612_all.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e597_height.contactHeight altitude lin3e93_sweep.p4.
From L3 Require Import lin3e91_chain lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e623_detail lin3e617_path lin3e584_row lin3e521_scale lin3e619_place lin3e552_scan lin3e549_bounds lin3e41_tow.
Local Open Scope nat_scope.
Local Opaque lin3e622_guard.newClock lin3e622_guard.firstSend profile lin3e622_guard.newPrice lin3e619_select.boundedPayment.
From L3 Require Import lin3e617_path.
Local Opaque lin3e529_join.newRows clockAt altitude dP.
From L3 Require Import lin3e623_stop lin3e689_next lin3e688_leaf lin3e688_law lin3e688_clock lin3e687_range lin3e621_exit.
Local Open Scope nat_scope.
Definition occupiedDate z := 1536*4^z-5.
Definition occupiedAt n bare q rho z dst :=
 let k:=level n in let P:=dP (profile k (S z)) in let g:=rowClock k z in
 let e:=altitude k (S z) in
 exists R v ds w, snd (exitRear bare q e rho)=den R 0inf /\
 exitBand q e v /\ length ds=S (S (S z)) /\ due ds 3 /\
 openRear n R ds P g (dbHeight P e) (dvHeight P e) w (occupiedDate z) dst /\
 observed P (g 2) (readyPair P (g 0) (g 1) (sendAt k z v)) w /\ w<>[] /\ List.tl w=[].
Theorem occupied_depth n bare q gd rho src z :
 let k:=level n in
 LevelInv n bare q gd rho src -> z+7<=k -> fitsDepth k z bare q gd ->
 exists dst,src -[tm]->+ dst /\ occupiedAt n bare q rho z dst.
Proof.
 intros k A L G. assert (K:7<=k) by lia.
 destruct (depth_merge n bare q gd rho src z A L G)
   as (s & Run & R & v & ds & x & Rear & B & X & Len & D & H & Gap & Pending).
 destruct (ready_at_depth k z bare q gd v x K L X G B) as (Armed & Hit & Space).
 destruct (detailed_request n (Fb1R (S n)) R ds (profile k (S z)) (rowClock k z) (sendAt k z v)
    s x (altitude k (S z)) (atPrice k z) K X H Pending D Armed Gap Hit Space)
    as (row & c & Move & End & Info).
 assert (E:callDate (clockAt ds 3-1)=occupiedDate z).
 { unfold occupiedDate. rewrite <- (proj2 (request_hours ds z Len)). lia. }
 destruct (touch_rear _ _ _ _ _ _ _ _ _ _ E End) as (dst & Path & Stop).
 exists dst. split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Move Path))|].
 exists R,v,ds,row. exact (conj Rear (conj B (conj Len (conj D (conj Stop Info))))).
Qed.
