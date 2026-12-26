From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e227_upper lin3e257_gate lin3e259_block lin3e283_live lin3e283_scheme lin3e288_profile lin3e313_five lin3e313_travel lin3e317_dated lin3e318_path lin3e318_select lin3e319_cut lin3e319_join lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e227_upper lin3e259_block lin3e283_scheme lin3e283_live lin3e137_cnt lin3e317_dated lin3e313_travel lin3e313_five lin3e288_profile.
Local Open Scope Z_scope.
From Coq Require Import String.
From L3 Require Import lin3e319_cut.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e319_join lin3e318_select lin3e318_path.
Local Open Scope nat_scope.
Local Opaque DatedInv cntA currentR lin3e313_peel.next_cash lin3e314_clock.reject_height lin3e289_level.output lin3e318_probe.choice decision at_choice returned.
Theorem blank_cutoff :
 decision row5 middle_cash 24 /\
 exists l Rt top mid row dst,
 let ss:=rows_at stack5 stamp5 195 (currentR 5 8 195) top in
 c0 -[L3]->+ mid /\ DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid /\
 mid -[L3]->+ row /\ at_target rejected_row stack5 ss 1 Rt row /\
 row -[L3]->* dst /\ c0 -[L3]->+ dst /\ at_choice row5 middle_cash 24 1 stack5 ss Rt dst /\
 ((tollL (dP row5)<=outR row5 middle_cash cut5)%Z ->
   returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 stamp5 195 top mid 0 cut5).
Proof.
 destruct five_entry as (l & R & Rt & start & top & c & m & entry & _ & _ & _ & _ & P & H).
 destruct (from_entry l Rt top entry H) as (D & mid & row & dst & Q & End & Path & At & Z0 & Cut & Return).
 pose proof (progress_trans _ _ _ _ P Q) as Run.
 split;[exact D|]. exists l,Rt,(out5 top),mid,row,dst. intro ss.
 refine (conj Run (conj End (conj Path (conj At (conj Z0 (conj _ (conj Cut Return))))))).
 eapply progress_evstep_trans;[exact (progress_trans _ _ _ _ Run Path)|exact Z0].
Qed.
