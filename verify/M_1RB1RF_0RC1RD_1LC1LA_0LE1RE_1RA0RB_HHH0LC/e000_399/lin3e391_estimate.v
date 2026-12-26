From L3 Require lin3e221_loop lin3e228_loop lin3e283_scheme lin3e287_level lin3e290_sizes lin3e303_exact lin3e312_equiv lin3e374_dates lin3e38_k2 lin3e38_up lin3e390_bits lin3e390_depth lin3e390_weights lin3e391_top lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e283_scheme lin3e290_sizes lin3e312_equiv lin3e390_depth lin3e391_top lin3e287_level lin3e303_exact lin3e390_bits lin3e390_weights lin3e374_dates lin3e228_loop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rows_at scheduled TInv lin3e227_relay.balanceAt sized covers TowD.
Theorem summit_estimate h n irr l R v x u y a b w A z Q top c j q E :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let r:=remB ka irr A Q in
 TowD ds -> zero_dates h z Q ->
 covers 0 h z Q q E -> (E+1<=35*Z.of_nat j)%Z ->
 window ka (indexB irr A Q) (waitB irr A Q) j ->
 DatedBoth n irr l R ds A z Q top c ->
 sized h D z Q r q /\ top_budget (D h) (top_input h D z Q r) top (visits_up h q).
Proof.
 intros ka D ds r T Z0 Budget Rate W [X U].
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r in X,U.
 set (ss:=rows_at ds z Q r top) in *. destruct ss as [|s t].
 { exact (False_rect _ (proj1 (proj2 U))). }
 assert (Head:Firstd (D 0) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 pose proof (hres2_K ka K) as Class.
 assert (Size:sized h D z Q r q).
 { apply (proj2 (dated_equiv h D z Q r s t top ka 0 q T Class (proj1 U) Head X
       Z0 (numeric_table ka v x u y a b w))).
   destruct (feed_bits _ _ _ _ E K W (covers_nonneg _ _ _ _ _ _ Budget) Rate) as [Pos Bits].
   exact (cover_prices _ _ _ _ _ _ _ _ K Budget Pos Bits). }
 exact (conj Size (top_ready h D z Q r s t top q T Class (proj1 U) Head X Z0 Size)).
Qed.
