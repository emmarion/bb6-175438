From BusyCoq Require TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_measured lin3e259_index lin3e263_age lin3e283_age lin3e283_scheme lin3e323_base lin3e336_piece lin3e336_rows lin3e337_keep lin3e340_class lin3e346_reset lin3e34_tr lin3e374_dates lin3e38_lvl lin3e38_sz lin3e41_tow lin3e445_end lin3e445_loop lin3e445_root lin3e463_keep lin3e464_gap lin3e464_piece lin3e464_relay lin3e464_terminal lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e38_sz lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e263_age lin3e283_age lin3e283_scheme lin3e259_index lin3e323_base lin3e374_dates lin3e445_root lin3e445_end lin3e445_loop lin3e463_keep lin3e337_keep lin3e336_piece lin3e336_rows lin3e464_piece lin3e464_relay lin3e464_gap lin3e464_terminal lin3e346_reset lin3e38_lvl lin3e340_class.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt last_cap lin3e346_margin.margin remB.
Theorem start_border n irr l Rt v A z Q top c (b:nat->nat) (T:list run->nat->list run->Prop) :
 let ka:=level n in let d:=lowD ka v in let P:=dP d in let r:=remB ka irr A Q in
 2<=A -> root_budget n irr A Q -> clockAt Q=0 ->
 last_cap d r (countAt (source z) Q) ->
 1<=P -> residues d -> Reserve P top ->
 b (Q+1)=S (countAt (source z) Q) -> (forall base,T base (Q+1) base) ->
 DatedBoth n irr l Rt [d] A z Q top c ->
 exists base dst, c -[tm]->+ dst /\
 border_read P (Pnx P) (b (Q+1)-b (Q+1+1)) base Rt /\
 Store n irr l v A (Q+1) b (T base) dst.
Proof.
 intros ka d P r B U C Fit Pos Res Pay Count Unit [X [V [F R]]].
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r in X,V,F,R. destruct (rows_at [d] z Q r top) as [|s t];[contradiction|].
 destruct (terminal_row z Q s (proj1 X) C) as (xs & G & ->).
 assert (M:length xs=countAt (source z) Q) by exact (proj2 (proj2 (proj1 X))).
 rewrite <-M in Fit,Count.
 rewrite <- (proj2 (proj2 X)) in Pay.
 destruct (named_terminal ka v xs G r K (proj1 V) (proj2 F) Fit)
    as (Valid & Len & Next & Last & Act).
 set (ys:=run_to_end P r xs).
 set (g:=exit_gap P G (last ys 0%Z)).
 assert (D:lin3e38_sz.RegSz P) by exact (regPL ka 1 K).
 assert (Mark:mark (Pnx P) g) by exact (terminal_gap P G _ D (proj1 Res) Pay Last).
 destruct (root_named n irr l v A Q c Rt [lvOf P (xs,G,None,None)] (last_zone P ys g) B U R Act)
   as (dst & Pre & H & Run).
 set (tail:=placed_run P g Rt).
 exists (leftover d (b (Q+1+1)) ys tail),dst. split;[exact Pre|]. split.
 - rewrite Count,<-Len. exact (border_remaining d ys _ g Rt Pos D Res Valid Mark).
 - exists ys,tail. split;[exact (eq_trans Len (eq_sym Count))|]. split;[exact Valid|]. split.
   + rewrite H. exact Next.
   + split;[exact (Unit _)|].
     unfold denZ,last_zone in Run. cbn [runsZ] in Run. rewrite split_trail in Run. exact Run.
Qed.
