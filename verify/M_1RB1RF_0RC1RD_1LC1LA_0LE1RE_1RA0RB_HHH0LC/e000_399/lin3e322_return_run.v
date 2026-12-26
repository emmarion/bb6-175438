From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e257_measured lin3e259_block lin3e283_live lin3e283_scheme lin3e288_profile lin3e313_five lin3e313_index lin3e315_run lin3e316_turn lin3e317_dated lin3e317_nine lin3e318_path lin3e319_cut lin3e319_cut_run lin3e319_join lin3e322_guard_run lin3e322_indices_run lin3e322_return lin3e38_up.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e319_cut lin3e313_five lin3e313_index lin3e318_path lin3e317_nine lin3e319_join lin3e288_profile lin3e257_measured lin3e316_turn lin3e283_live lin3e137_cnt lin3e259_block.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e315_run lin3e283_scheme lin3e317_dated.
From Coq Require Import String.
Import ListNotations.
From L3 Require Import lin3e322_return.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque DatedInv currentR cntA lin3e318_probe.choice first_bad lin3e257_gate.outR at_choice changed lin3e316_place.place_guard.
Theorem blank_paid :
 first_bad row5 middle_cash 24=12 /\ cut5=14 /\
 exists l Rt top mid contact,
 let ss:=rows_at stack5 stamp5 195 (currentR 5 8 195) top in
 c0 -[L3]->+ mid /\ DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid /\
 c0 -[L3]->+ contact /\ at_choice row5 middle_cash 24 1 stack5 ss Rt contact /\
 returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 stamp5 195 top mid 0 14.
Proof.
 destruct lin3e322_indices_run.blank_indices as [I0 J].
 destruct (proj2 lin3e319_cut_run.blank_cutoff) as (l & Rt & top & mid & row & contact & P & T & _ & _ & _ & Q & At & R).
 rewrite J in R.
 split;[exact I0|]. split;[exact J|].
 exists l,Rt,top,mid,contact. intro ss.
 exact (conj P (conj T (conj Q (conj At (R (proj2 (proj2 (proj2 lin3e322_guard_run.middle_tests)))))))).
Qed.
Theorem blank_1696 :
 exists l Rt st es ts dst, List.length (rsOf (remaining st 14))=10 /\
 c0 -[L3]->+ dst /\
 DatedInv 1 (cntA 2 true) l (changed row5 middle_cash st 14 es ts Rt)
   [lowD 5 3] 8 stamp5 196 post196 dst.
Proof.
 destruct five_entry as (l & R & Rt & start & top & c & m & entry & _ & _ & _ & _ & P & H).
 destruct (nine_reset l Rt top entry H (proj2 (proj2 lin3e322_guard_run.middle_tests)))
   as (st & es & ts & dst & M & Run & End).
 exists l,Rt. exists st. exists es. exists ts. exists dst.
 exact (conj M (conj (progress_trans _ _ _ _ P Run) End)).
Qed.
