From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_start lin3e257_measured lin3e259_block lin3e283_live lin3e283_scheme lin3e284_shelf lin3e312_block lin3e313_five lin3e316_turn lin3e317_nine lin3e319_cut lin3e322_guard_run lin3e322_return lin3e341_back lin3e341_return lin3e341_stored lin3e343_gap_run lin3e343_return lin3e343_view lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e221_start lin3e259_block lin3e283_scheme lin3e283_live lin3e316_turn lin3e257_measured lin3e312_block lin3e284_shelf lin3e313_five lin3e317_nine.
Local Open Scope Z_scope.
From Coq Require Import String.
From L3 Require Import lin3e343_return.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e322_return lin3e319_cut lin3e221_start lin3e341_stored lin3e343_view lin3e341_back lin3e341_return.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e340_class.mark lin3e343_read.stored lin3e257_budget.brief lin3e343_read.report lin3e313_peel.next_cash.
Local Opaque rows_at Back lin3e137_cnt.cntA changed lin3e316_place.place_guard DatedInv.
Theorem paid_return l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 exists st es ts dst, PaidBack st es ts (out5 top) /\ c -[L3]->+ dst /\
 DatedInv 1 count5 l (changed row5 middle_cash st 14 es ts Rt)
   [lowD 5 3] 8 stamp5 196 post196 dst.
Proof.
 intro T.
 pose proof (nine_return l Rt top c T (proj2 (proj2 lin3e322_guard_run.middle_tests))) as Y.
 destruct Y as (mid & P & X & Return).
 destruct Return as (es & low & st & ts & dst & E & Len & Rows & _ & Run & End).
 pose proof (dated_budget 1 count5 l Rt stack5 8 stamp5 195 (out5 top) mid X) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 change ([row5;high5]=row5::es) in E.
 assert (EE:es=[high5]) by exact (eq_sym (f_equal (@tl ldat) E)).
 change (rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top)=List.app low (st::ts)) in Rows.
 destruct X as [S0 [I0 _]].
 change (scheduled stack5 (rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top)) stamp5 195 (out5 top)) in S0.
 change (TInv stack5 (rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top))) in I0.
 rewrite Rows in S0,I0.
 exists st,es,ts,dst. split.
 { split;[exact (back195 low st es ts (out5 top) EE Len L S0 I0)|].
   rewrite (second_payment (lowD 5 3) row5 high5 [] stamp5 195 (currentR 5 8 195) (out5 top)
     low st ts Len Rows).
   exact lin3e343_gap_run.paid191. }
 split;[exact (progress_trans _ _ _ _ P Run)|].
 rewrite one_cash,one_reset,std_low,std_mid in End.
 exact End.
Qed.
