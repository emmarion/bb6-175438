From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e257_measured lin3e258_scale lin3e259_block lin3e283_scheme lin3e287_test lin3e288_table lin3e316_truncate lin3e316_turn lin3e317_dated lin3e317_prefix lin3e317_sent lin3e317_split lin3e374_dates lin3e38_k2 lin3e38_up lin3e41_tow lin3e439_turn lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e228_loop lin3e223_cycle lin3e227_relay lin3e221_loop lin3e259_block lin3e283_scheme lin3e316_truncate lin3e316_turn lin3e257_measured lin3e258_scale lin3e287_test lin3e288_table lin3e317_sent lin3e317_prefix lin3e38_k2 lin3e137_cnt lin3e317_split lin3e317_dated lin3e374_dates lin3e439_turn.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition returned_both n irr l Rt m D A z Q top c h j :=
 let ds:=D 0::row_tail m D in let r:=remB (level n) irr A Q in
 let states:=rows_at ds z Q r top in
 exists es low st ts dst,
 row_tail m D=row_tail h D++D (S h)::es /\ length low=S h /\
 states=low++st::ts /\ length (rsOf st)=amount (S h) D z Q r /\
 c -[tm]->+ dst /\
 DatedBoth n irr l (changed (D (S h)) (cash (S h) D z Q r) st j es ts Rt)
    (D 0::row_tail h D) A z (Q+1) (last_reset h D z Q r) dst.
Local Opaque rows_at scheduled TInv lin3e228_free.Aligned balanceAt lin3e316_place.place_guard cash amount last_reset.
Theorem place_dated_both n irr l Rt m D v A z Q top c h j :
 let ka:=level n in
 let ds:=D 0::row_tail m D in let r:=remB ka irr A Q in
 2<=A -> window ka (indexB irr A Q) (waitB irr A Q) 2 ->
 2*pairsB irr A (Q+1)<=cntA (S n) irr -> D 0=lowD ka v -> S h<=m ->
 TowD ds -> uniform m D -> sent (S h) D z Q r -> guard_at (S h) D z Q r j ->
 DatedBoth n irr l Rt ds A z Q top c ->
 returned_both n irr l Rt m D A z Q top c h j.
Proof.
 intros ka ds r B Win Count E Bound L G Send (W & J & Guard) H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (P:pairsB irr A (Q+1)=fourMore (pairsB irr A Q)) by (unfold pairsB,pairsAt,fourMore;lia).
 assert (I1:indexB irr A (Q+1)=nextEight (indexB irr A Q)) by (unfold indexB,indexAt,pairsAt,nextEight;lia).
 assert (T1:waitB irr A (Q+1)=twoExtra (waitB irr A Q)) by (unfold waitB,waitingAt,twoExtra;lia).
 rewrite P in Count.
 unfold DatedBoth in H. unfold returned_both. cbv zeta. fold ka r ds in H |- *.
 destruct H as [X U]. destruct (rows_at ds z Q r top) as [|s t];[contradiction|].
 pose proof (schedule_length _ _ _ _ _ X) as Len. unfold ds in Len.
 cbn [length] in Len. rewrite tail_count in Len.
 destruct (state_parts h t ltac:(lia)) as (ss & st & ts & Len0 & ->).
 destruct (tail_parts m h D Bound) as [es Split].
 unfold ds in L,X,U. rewrite Split in L,X,U.
 assert (F:Firstd (D 0) r (rsOf s)).
 { rewrite E in U |- *. exact (proj2 (proj1 (proj2 U))). }
 assert (K0:fixedClass (D 0)).
 { rewrite E. exact (hres2_K ka ltac:(lia)). }
 destruct (paid_prefix h D es s ss st ts z Q r top Len0 L K0 (proj1 U) F X
   (fun i H0=>G i (Nat.lt_le_trans _ _ _ H0 Bound)) Send) as (First & M & Pay & Next).
 rewrite <-M in J.
 assert (Size:length ss=length (row_tail h D)) by (rewrite tail_count;exact Len0).
 pose proof (proj1 (truncate_data (D 0::row_tail h D) (s::ss) (D (S h)) st es ts
     (f_equal S Size) L (proj1 U))) as LD.
 rewrite E in LD,L,U,Pay,Next.
 destruct (truncate_both n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l Rt
   (ka+5) (ka+6) v (row_tail h D) s ss (D (S h)) es st ts c 2 (cash (S h) D z Q r) j
   Size L W First Pay J Guard Win Count U) as (dst & Path & Post).
 exists es,(s::ss),st,ts,dst.
 refine (conj Split (conj (f_equal S Len0) (conj eq_refl (conj M (conj Path _))))).
 rewrite E. refine (enter_both n irr l _ (ka+5) (ka+6) v _ _ A z (Q+1) _ dst LD Next _).
 rewrite P,I1,T1. exact Post.
Qed.
