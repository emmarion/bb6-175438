From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e41_tow lin3e521_scale lin3e552_scan lin3e584_plan lin3e584_row lin3e605_dispatch lin3e606_gate lin3e612_all lin3e614_cap lin3e614_room lin3e615_edit lin3e617_path lin3e619_join lin3e619_place lin3e619_select lin3e619_top lin3e622_guard lin3e623_detail lin3e623_entry lin3e623_resume lin3e91_chain lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan lin3e91_chain lin3e606_gate lin3e605_dispatch lin3e614_cap lin3e612_all lin3e615_edit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e599_stop.requestDate lin3e597_height.contactHeight altitude lin3e93_sweep.p4.
From L3 Require Import lin3e619_select lin3e91_chain lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e623_entry lin3e623_resume lin3e623_detail lin3e619_join lin3e619_top lin3e617_path lin3e622_guard lin3e584_row lin3e521_scale lin3e619_place lin3e552_scan lin3e41_tow lin3e614_room lin3e614_cap.
Local Open Scope nat_scope.
Local Opaque newClock firstSend profile newPrice boundedPayment.
Definition secondRequest n bare q rho dst :=
 let k:=level n in let d:=profile k 1 in let P:=dP d in
 let g:=newClock k in let e:=altitude k 1 in
 exists R v ds w,
 snd (exitRear bare q e rho)=den R 0inf /\ boundedPayment k q v /\
 length ds=3 /\ due ds 3 /\
 waitingAt n (Fb1R (S n)) R ds P g 2 (dbHeight P e) (dvHeight P e) w dst /\
 observed P (g 2) (readyPair P (g 0) (g 1) (firstSend k v)) w /\ w<>[] /\ List.tl w=[].
Theorem second_entry n bare q gd rho src :
 let k:=level n in
 LevelInv n bare q gd rho src -> inRange k bare q gd ->
 exists dst,src -[tm]->+ dst /\ secondRequest n bare q rho dst.
Proof.
 intros k A G.
 assert (K:7<=k) by (pose proof (proj1 A);unfold k,level;lia).
 destruct (three_entry _ _ _ _ _ _ A G) as (s & Run & R & v & w & F & B & J & Free).
 destruct (J v (credit_level k bare q v (proj1 G) (proj1 B))) as [Rest T].
 destruct (ample k K) as (x & X & L).
 destruct (resume_three n (Fb1R (S n)) R _ _ _ 2 125 x (paidRows v w) s
    K X L Rest T Free) as (ds & c & Len & D & Path & Pending).
 destruct (active_horizon k ds K Len) as (y & Y & Y0).
 destruct (next_guards _ _ _ _ _ K G B) as (Armed & Gap & Hit & Space).
 destruct (detailed_request n (Fb1R (S n)) R ds (profile k 1) (newClock k) (firstSend k v)
    c y (altitude k 1) (newPrice k) K Y Y0 Pending D Armed Gap Hit Space)
    as (row & dst & Move & End & Info).
 exists dst. split.
 - exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Path Move)).
 - exists R,v,ds,row. exact (conj F (conj B (conj Len (conj D (conj End Info))))).
Qed.
