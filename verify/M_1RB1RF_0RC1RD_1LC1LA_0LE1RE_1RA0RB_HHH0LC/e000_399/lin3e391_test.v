From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e257_jump lin3e277_rows lin3e283_scheme lin3e283_test lin3e287_level lin3e288_table lin3e289_lower lin3e312_block lin3e374_dates lin3e38_k2 lin3e390_bits lin3e390_depth lin3e390_span lin3e391_column lin3e391_estimate lin3e391_margin lin3e391_narrow lin3e391_range lin3e391_top lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e283_scheme lin3e289_lower lin3e390_depth lin3e287_level lin3e288_table lin3e283_test lin3e312_block lin3e277_rows lin3e228_loop lin3e374_dates lin3e390_span lin3e390_bits lin3e391_top lin3e391_estimate lin3e391_column lin3e391_range lin3e391_margin lin3e391_narrow lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition short_column h D z Q r e top :=
 let d:=D h in let x:=column_input h D z Q r in
 column_fits h D z Q r /\
 gap_band (dP d) e (gap_at (dP d) top) /\ narrow d x top /\ last_test d x top.
Local Opaque rows_at scheduled TInv lin3e227_relay.balanceAt lin3e290_sizes.sized covers TowD uniform affineAt top_input visits_up narrow last_test column_input column_fits jumpR.
Theorem column_test h n irr l R v x u y a b w A z Q c j q E e token :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let d:=D h in let P:=dP d in
 let top:=empty_fields token in
 2<=A -> TowD ds -> uniform h D -> synced h z Q q ->
 appendRow ds (D (S h)) z (Q+q)<>[] ->
 covers 0 h z Q (S q) E -> (E+1<=35*Z.of_nat (q+j))%Z ->
 window ka (indexB irr A Q) (waitB irr A Q) (q+j) ->
 visits_up h q=3 -> visits_up h (S q)=4 ->
 LvD d -> RegA P -> 2*P+7<=e -> e+3<=Pnx P ->
 (p4 (S e)<=Z.of_nat token<=16*p4 e)%Z ->
 DatedBoth n irr l R ds A z Q top c ->
 short_column h D z (Q+q) (remB ka irr A (Q+q)) e (outputB h D ka irr z A Q top q).
Proof.
 intros ka D ds d P top B T G Sync Full Budget Rate W Three Four L R0 Low Up Y Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (summit_estimate h n irr l R v x u y a b w A z Q top c (q+j) (S q) E
    T (sync_zero _ _ _ _ Sync) Budget Rate W Start) as [Size Last].
 fold ka D in Size,Last. rewrite Four in Last.
 set (r:=remB ka irr A Q) in *.
 destruct Start as [X U]. fold ka r in X,U. set (ss:=rows_at ds z Q r top) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 destruct (column_correct h D z Q r q top s t (D (S h)) T (hres2_K ka K) (proj1 U)
    (proj2 (proj1 (proj2 U))) X G Sync Full Size) as [Fit Eq].
 assert (Next:remB ka irr A (Q+q)=affineAt (D 0) r q).
 { refine (origin_feed ka irr A Q (S q) v j K B _ q (le_n _)).
   replace (S q-1) with q by lia. exact W. }
 unfold short_column,outputB. fold r. rewrite Next,Eq,output_top,Three. split;[exact Fit|].
 set (m:=top_input h D z Q r) in *.
 assert (J:affineAt (D h) m 3=fst (jumpR (D h) m top 3)).
 { rewrite jump_exact,balance_index by exact (proj1 (proj2 L)). reflexivity. }
 rewrite J. exact (short_three d e m token L R0 (conj Low Up) Y Last).
Qed.
