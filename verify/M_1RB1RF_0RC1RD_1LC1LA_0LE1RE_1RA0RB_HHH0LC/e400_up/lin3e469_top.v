From L3 Require lin3e221_loop lin3e257_forget lin3e258_scale lin3e283_scheme lin3e287_level lin3e289_lower lin3e303_exact lin3e312_block lin3e336_rows lin3e344_last lin3e346_reset lin3e374_dates lin3e38_k2 lin3e38_up lin3e390_depth lin3e390_weights lin3e391_top lin3e41_tow lin3e42_fast lin3e435_exact lin3e469_budget.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e257_forget lin3e258_scale lin3e283_scheme lin3e289_lower lin3e390_depth lin3e374_dates lin3e287_level lin3e391_top lin3e38_up lin3e312_block lin3e38_k2 lin3e435_exact.
Import ListNotations.
From L3 Require Import lin3e336_rows lin3e42_fast lin3e346_reset.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rows_at lin3e227_relay.balanceAt lin3e316_place.behind TInv scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e344_last lin3e303_exact lin3e390_weights lin3e469_budget.
Local Open Scope nat_scope.
Local Opaque top_input lin3e257_jump.jumpR Reserve lin3e290_sizes.sized Charges.
Theorem priced_three h n irr l R v x u y a b w A z Q top c q :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let r:=remB ka irr A Q in let d:=D h in
 TowD ds -> synced h z Q q -> visits_up h q=3 ->
 exact_prices ka irr A Q h z q ->
 LvD d -> RegA (dP d) -> residues d -> fixedClass d -> phaseR top=0 ->
 Reserve (dP d) top ->
 DatedBoth n irr l R ds A z Q top c ->
 Charges (dP d) (outputB h D ka irr z A Q top q).
Proof.
 intros ka D ds r d T Cl Count Good L B M Fix Ph G [X U].
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r in X,U. set (ss:=rows_at ds z Q r top) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 assert (Head:Firstd (D 0) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 pose proof (hres2_K ka K) as Class.
 pose proof (sync_zero h z Q q Cl) as Z0.
 pose proof (dated_equiv h D z Q r s t top ka 0 q T Class (proj1 U) Head X
       Z0 (numeric_table ka v x u y a b w)) as J.
 pose proof (top_ready h D z Q r s t top q T Class (proj1 U) Head X Z0 (proj2 J Good)) as Budget.
 rewrite Count in Budget.
 unfold outputB. rewrite output_top,Count. exact (charges_three d _ _ L B M Fix Ph Budget G).
Qed.
