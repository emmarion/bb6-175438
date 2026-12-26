From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e251_size lin3e254_loop lin3e257_budget lin3e257_measured lin3e268_profile lin3e283_live lin3e283_request lin3e284_shelf lin3e288_higher lin3e298_five lin3e305_after lin3e306_link lin3e307_lag lin3e312_dates lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e283_live lin3e257_measured lin3e283_request lin3e137_cnt lin3e312_dates lin3e284_shelf lin3e268_profile lin3e288_higher lin3e298_five lin3e254_loop lin3e251_size lin3e306_link lin3e305_after lin3e307_lag.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque cntA DatedInv full4 scale256 higher lin3e296_ready.ready_at.
Theorem five_entry :
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 exists L R R' start top c mid dst,
 c0 -[L3]->+ c /\ c -[L3]->+ mid /\
 DatedInv 1 (cntA 2 true) L R ds 8 (delayed 8 1 1 1) 80 start mid /\
 mid -[L3]->+ dst /\ c0 -[L3]->+ dst /\
 DatedInv 1 (cntA 2 true) L R' ds 8 (delayed 8 1 1 2) 144 top dst.
Proof.
 intro ds.
 destruct five_contact_input as (L & Rt & v & g & c & Run & Ready).
 destruct (Ready 7 (le_n _)) as (_ & K & I0 & E).
 assert (Look:long_enough 8 1 1 1 100) by (change (3260<=3503);exact (Nat.le_add_r 3260 243)).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 destruct (train_horizon 7 1 1 1 true L Rt 3 12 13 3 14 15 0 8 1 64
   (brief (full4 5 v g)) c 100 15 scale256 K I0 E (le_n 1) Look Reg Gates)
   as (_ & _ & Budget & _ & _ & R & mid & h & _ & P & First & _ & _ & _ & _ & _ & _ & _ &
       dst & Path & Both & End).
 assert (D:TowD ds).
 { exact (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) Budget). }
 pose proof (set_lag 1 (cntA 2 true) L _ 3 (d3K 5 12 13 3) (higher 5 14 15 0)
    1 8 1 144 _ dst 1 2 D End) as Last.
 exists L,R. do 3 eexists. exists c,mid,dst.
 exact (conj Run (conj P (conj First (conj Path (conj (progress_trans _ _ _ _ Run Both) Last))))).
Qed.
