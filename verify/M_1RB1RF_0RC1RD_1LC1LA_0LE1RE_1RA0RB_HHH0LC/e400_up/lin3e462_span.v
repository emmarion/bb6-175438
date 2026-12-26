From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e257_measured lin3e316_cross lin3e323_place.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e323_land lin3e111_item lin3e336_rows.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e336_piece lin3e461_rows lin3e374_dates lin3e446_cuts lin3e462_plan lin3e462_rows lin3e337_keep lin3e338_segment lin3e462_piece lin3e462_bounds lin3e462_prices lin3e447_six lin3e434_base.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition PropBoth ka irr v A q (counts:nat->nat) (T:nat->list run->Prop) :=
 let d:=lowD ka v in let r:=remB ka irr A q in
 forall ys tail, length ys=counts (q+1) -> valid_writes d ys -> Firstd d r ys ->
 T q tail ->
 T (q+1) (leftover d (counts (q+1+1)) (fresh_prefix d r ys)
    (placed_run (dP d) (row_pay d r ys) tail)).
Definition stack6 base q R :=
 SectionR (repeat (band_row (upperP 6) 18) (q-801)) R base.
Lemma start_stack R : stack6 R 801 R.
Proof. exists (@nil lin3e111_item.item). split; [reflexivity|constructor]. Qed.
Lemma pos6 : 1<=upperP 6.
Proof. unfold upperP,Pnx. lia. Qed.
Local Opaque remB upperP valid_writes Firstd.
Theorem row_date q ys :
 let d:=lowD 6 3 in let r:=remB 6 false 24 q in let P:=upperP 6 in
 801<=q<=823 -> length ys=prefix6 (q+1) -> valid_writes d ys -> Firstd d r ys ->
 length (row_gaps d r ys)=length ys /\ band_marks P (row_gaps d r ys) /\ wide_end_ok P (row_pay d r ys).
Proof.
 intros d r P Q Len V F.
 destruct (ready_line q Q) as [[J _] [[Z|Fit] _]];[lia|].
 pose proof (prices23 (q-800) ltac:(lia)) as E. cbv zeta in E.
 replace (800+(q-800)) with q in E by lia.
 replace (line6 (q-800)) with (prefix6 (q+1)) in E by (unfold line6,prefix6;lia).
 rewrite <-Len in E,Fit.
 exact (band_scale 6 3 ys r ltac:(clear;lia) res6 V F Fit
  (band_price 6 3 r (length ys) ltac:(clear;lia)
    (root_kappa 6 (proj2 (proj2 (proj2 start_six)))) (proj1 E) (proj2 E))).
Qed.
Theorem push_row base q : 801<=q<823 -> PropBoth 6 false 3 24 q prefix6 (stack6 base).
Proof.
 intro H. unfold PropBoth. cbv zeta. intros ys tail L V F T.
 destruct (row_date q ys ltac:(lia) L V F) as (Len & M & E).
 pose proof (keep_band (lowD 6 3) (remB 6 false 24 q) ys tail (prefix6 (q+1+1)) pos6 Len M E) as W.
 rewrite L in W.
 replace (prefix6 (q+1)-prefix6 (q+1+1)) with 18 in W by (unfold prefix6;lia).
 unfold stack6. replace (q+1-801) with (S (q-801)) by lia.
 exact (add_band _ _ _ _ _ _ W T).
Qed.
Theorem close_stack6 base ys tail :
 let d:=lowD 6 3 in let r:=remB 6 false 24 823 in
 length ys=10 -> valid_writes d ys -> Firstd d r ys -> stack6 base 823 tail ->
 SectionR rows6 (runsZ (dP d) (paid_zone d r ys) tail) base.
Proof.
 intros d r L V F T.
 destruct (row_date 823 ys ltac:(lia) L V F) as (Len & M & E).
 pose proof (band_piece _ _ _ tail pos6 M E) as W.
 rewrite Len,L in W. rewrite detach. exact (add_band _ _ _ _ _ _ W T).
Qed.
