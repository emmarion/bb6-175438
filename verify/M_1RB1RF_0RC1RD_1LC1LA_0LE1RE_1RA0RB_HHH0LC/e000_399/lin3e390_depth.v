From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e283_scheme lin3e285_index lin3e287_level lin3e287_test lin3e288_table lin3e289_cost lin3e289_lower lin3e290_sizes lin3e303_exact lin3e312_block lin3e374_dates lin3e38_k2 lin3e38_up lin3e390_bits lin3e390_paid lin3e390_span lin3e390_weights lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e38_k2 lin3e137_cnt lin3e221_loop lin3e228_loop lin3e283_scheme lin3e285_index lin3e287_test lin3e288_table lin3e289_lower lin3e289_cost lin3e290_sizes lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e287_level lin3e303_exact lin3e312_block lin3e390_span lin3e390_paid lin3e390_bits lin3e390_weights.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition descriptors h (D:nat->ldat) := D 0::row_tail h D.
Definition outputB h D ka irr z A Q top q :=
 result_at h D z Q (remB ka irr A Q) top q.
Local Opaque rows_at scheduled TInv lin3e227_relay.balanceAt cntA history payable_at sized cost_at result_at uniform covers TowD.
Theorem priced_depth h n irr l R v x u y a b w A z Q top c j q E src :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let r:=remB ka irr A Q in
 2<=A -> TowD ds -> uniform h D -> synced h z Q q ->
 covers 0 h z Q q E -> (E+1<=35*Z.of_nat (q-1+j))%Z ->
 2<=j -> window ka (indexB irr A Q) (waitB irr A Q) (q-1+j) ->
 2*pairsB irr A (Q+q)<=cntA (S n) irr ->
 src -[tm]->+ c -> DatedBoth n irr l R ds A z Q top c ->
 exists dst,src -[tm]->+ dst /\
 DatedBoth n irr l R ds A z (Q+q) (outputB h D ka irr z A Q top q) dst.
Proof.
 intros ka D ds r B T G S0 Budget Rate L W J Path Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (origin_feed ka irr A Q q v j K B W) as F.
 set (f:=feedB ka irr A Q) in *.
 assert (Paid:payable_at q ds (D (S h)) z Q f top /\
   history q ds (D (S h)) z Q f top=outputB h D ka irr z A Q top q).
 { destruct Start as [X U]. fold ka r in X,U.
   set (ss:=rows_at ds z Q r top) in *. destruct ss as [|s t].
   { exact (False_rect _ (proj1 (proj2 U))). }
   assert (Head:Firstd (D 0) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
   pose proof (hres2_K ka K) as Class.
   pose proof (prefix_cost h D z Q r f top s t q T Class (proj1 U) Head X S0 G F) as [P H].
   assert (Cost:cost_at h D z Q r top q).
   { apply (proj2 (sizes_exact h D z Q r top s t q T Class (proj1 U) Head X S0 G)).
     apply (proj2 (dated_equiv h D z Q r s t top ka 0 q T Class (proj1 U) Head X
       (sync_zero h z Q q S0) (numeric_table ka v x u y a b w))).
     destruct (feed_bits _ _ _ _ E K W (covers_nonneg _ _ _ _ _ _ Budget) Rate) as [Pos Bits].
     exact (cover_prices _ _ _ _ _ _ _ _ K Budget Pos Bits). }
   exact (conj (proj2 P Cost) (H Cost)). }
 destruct Paid as [P H]. rewrite <-H.
 exact (paid_span n irr l R (ka+5) (ka+6) v (row_tail h D) (D (S h)) A z Q top c j q src
   B T L W J (fun i=>no_birth h D (D (S h)) z Q q i S0) P Path Start).
Qed.
