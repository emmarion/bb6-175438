From L3 Require lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e233_train lin3e242_limit lin3e255_tick lin3e257_budget lin3e257_gate lin3e259_index lin3e279_rows lin3e41_tow lin3e505_clock lin3e525_pass lin3e525_tick lin3e526_scan lin3e583_call lin3e93_sweep lin3h05_origin lin3h07_free lin3h09_down lin3h09_frozen lin3h09_side lin3h12_route lin3h12_token lin3h13_price lin3h13_start lin3h14_open lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_all lin3h17_e546_cut lin3h17_e546_gate lin3h17_e557_band lin3h17_e595_range lin3h18_cycle lin3h52_chain lin3h52_root lin3h56_fact.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick lin3e213_train lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e255_tick lin3e259_index lin3e223_place lin3e20_zone lin3e505_clock lin3e526_scan lin3e279_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent outR.
From L3 Require Import lin3e525_pass lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e525_pass lin3e255_tick lin3h15_e504_class lin3h17_e546_all.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e213_train lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h07_free lin3h09_side lin3h12_route lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3e233_train lin3e41_tow lin3e20_zone lin3e279_rows lin3h09_down lin3h13_price lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e257_gate lin3e259_index lin3h15_e505_pay lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h17_e595_range lin3h18_cycle lin3h13_start lin3h52_root lin3h52_chain lin3h56_fact.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3h17_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation root_outD := (@lin3h52_root.root_outD LINE_).
Local Notation root_chainD := (@lin3h52_chain.root_chainD LINE_).
Lemma fact_tick ka Q m G g gf c a p z :
 let v:fields:=(m,G,Some g,Some gf) in
 6<=ka -> matureLine ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 stateFact c (upperP ka) (due ka Q) a p (line ka Q v z) ->
 stateFact c (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) a p z.
Proof.
 intros v K ML H O B (i & j & k & Pay). unfold v in *. clear v.
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K ML H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (W:budgeted (root ka i j k) (due ka Q) (writes ka Q m))
   by exact (conj (root_ok ka i j k ltac:(lia)) (conj P4 (lower_tested _ _ _ _ _ P4 L))).
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B). subst G.
 assert (Len:length rs=m) by (unfold rs,writes;rewrite map_length,seq_length;reflexivity).
 rewrite <-Y in F,Pay |- *.
 assert (S1:scanned (root ka i j k) (due ka Q) rs).
 { split;[exact W|]. split;[exact F|].
   change (dP (root ka i j k)) with (upperP ka). rewrite Len,Y. exact (root_outD ka Q i j k m). }
 pose proof (transfer_factD c (root ka i j k) (due ka Q) rs g gf a p z S1 B
   (lin3e583_call.prior_pay _ _ _ _ Pay)) as R.
 change (dP (root ka i j k)) with (upperP ka) in R. intro A. apply R.
 exact A.
Qed.
Lemma fact_lift ka D G c a p z :
 7<=ka -> matureLine ka -> ka+7<=spanT D -> rootLimit ka (2*D+3) -> rowReady ka D G ->
 stateFact c (upperP ka) (due ka (2*D+3)) a p (line ka (2*D+3) (lastRow ka D G) z) ->
 stateFact c (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p z.
Proof.
 intros K ML S0 H3 (F & O & B). assert (K6:6<=ka) by lia.
 destruct (regular_gate ka D G K S0 (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 revert O B. rewrite last_shape. intros O B.
 exact (fact_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) c a p z K6 ML H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay)))).
Qed.
Theorem cover_rootD ka c N M D u (fn:nat->Z) a p y z :
 7<=ka -> matureLine ka -> 2<=D -> (forall k, k<=M -> ka+7<=spanT (D+2*k)) ->
 rootLimit ka (2*(D+2*M)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall k, k<=M -> fn (u+k)=amtD ka (D+2*k)) -> 2*D+3+4*M<N ->
 coveredD c (upperP ka) (due ka) N (2*D+3) a p y (rowD ka D z) ->
 coveredD c (Pnx (upperP ka)) fn (u+M) u a p y z.
Proof.
 intros K ML D2 Sp H Y E HN C q a1 j g t L U. assert (K6:6<=ka) by lia.
 destruct (root_chainD ka q D u fn a p y z a1 j g t K ML D2 (fun k Hk=>Sp k ltac:(lia))
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y (fun k Hk=>E k ltac:(lia)) U) as (A & Y2).
 pose proof (C (4*q) a1 j g _ ltac:(lia) A) as Z0.
 rewrite (E q ltac:(lia)),amtD_eq.
 apply (fact_lift ka (D+2*q) (refund ka (D+2*q-2)) c a1 j t K ML (Sp q ltac:(lia))
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y2).
 rewrite rowD_eq in Z0. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Z0 by lia. exact Z0.
Qed.
End Line.
Lemma fact_cases c P r a j t : (j<=c -> stateFact c P r a j t) -> stateFact c P r a j t.
Proof.
 intro H. split.
 - intros Ea d ds row ss p E1 E2 E3 SP Sc Cap.
   refine (proj1 (H _) Ea d ds row ss p E1 E2 E3 SP Sc Cap). unfold lin3e233_train.z3 in Cap. lia.
 - intros Ea ds ss C x v p E1 E2 Dr Sc Rg X0 X1 Cap.
   refine (proj2 (H _) Ea ds ss C x v p E1 E2 Dr Sc Rg X0 X1 Cap). unfold lin3e242_limit.finalSize in Cap. lia.
Qed.
Theorem far_factD n Fb tail Q a s g z mid c :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 (forall e, s+2<=e<=c -> (32*p4 e<=Z.of_nat g)%Z) ->
 irrFar n Fb a s g tail Q z mid ->
 stateFact c (upperP ka) (lineT ka Q) a s z.
Proof.
 intros ka Young Room Pay Far. split.
 - intros -> d ds row ss p -> -> E H Sc Cap.
   set (f0:=3+lin3e233_train.z3 (lin3e279_rows.child_size (d::ds)) p) in *.
   assert (L:S (S p)<f0) by (unfold f0,lin3e233_train.z3;lia).
   pose proof (Pay f0 ltac:(unfold f0,lin3e233_train.z3 in *;lia)) as Pay2.
   pose proof (lin3h09_down.paidG_eq p) as Pd. assert (Mo:=lin3h12_route.four_le p f0 ltac:(clear - L;lia)).
   pose proof (four_pos f0) as Po.
   assert (Paid:lin3h09_down.paidG p<=g) by (clear - Pd Mo Po Pay2;lia).
   assert (High:(16*p4 f0<=Z.of_nat g)%Z) by (clear - Po Pay2;lia).
   exact (proj1 (lin3h13_price.exit_priced n Fb Q d ds row ss mid p g tail E Sc Paid High Young Room H Far)).
 - intros -> ds ss C x v p -> -> Dr Sc Rg X0 X1 Cap.
   pose proof (Pay (lin3e242_limit.finalSize (PEof C) p) ltac:(unfold lin3e242_limit.finalSize,PEof in *;lia)) as Pay2.
   pose proof (lin3h12_token.frozen_cap n Fb false (S p) g tail Q ds ss C x v mid p Rg X0 X1 Sc Dr Far) as Hi.
   destruct Far as (F & R & Side & Free).
   destruct (lin3h09_frozen.frozen_round n Fb R Q ds ss C x v mid p g tail Young Room Sc Pay2 F Dr Side Free)
     as (y & b & T & dst & (Ye & Yv) & _).
   cbv zeta in Hi. rewrite <-Ye in Hi |- *.
   exact (lin3h13_price.band_frozen (S (p+PEof C)) (lin3e242_limit.finalSize (PEof C) p) (Z.of_nat y) eq_refl Yv Hi).
Qed.
Theorem far_coveredD n Fb tail Q N a s g z mid c :
 let ka:=level n in
 first_dateO true ka=0 -> roomAtO true n N ->
 (38*p4 c<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z mid ->
 coveredD c (upperP ka) (fun J=>lineT ka J) N Q a s g z.
Proof.
 intros ka Yg Room Res Far q a1 j g1 t L A. apply fact_cases. intro Jc.
 destruct (scheduleY n Fb tail q Q a s g z a1 j g1 t mid ltac:(fold ka;rewrite Yg;lia)
   ltac:(intro Hq;apply (earlier_roomO true n (Q+q-1) N);[lia|exact Room]) A
   ltac:(pose proof (lin3h12_route.four_le j c Jc);lia) Far) as (dst & _ & Far2 & Lo & Hi).
 apply (far_factD n Fb tail (Q+q) a1 j g1 t dst c ltac:(fold ka;rewrite Yg;lia)
   (earlier_roomO true n (Q+q) N ltac:(lia) Room));[|exact Far2].
 intros e He.
 pose proof (lin3h12_route.four_lt j (S j) ltac:(lia)) as M1.
 pose proof (lin3h12_route.four_le (S (S j)) e ltac:(lia)) as M2.
 pose proof (lin3h12_route.four_lt (S j) (S (S j)) ltac:(lia)) as M3.
 pose proof (lin3h12_route.four_le e c ltac:(lia)) as M4.
 pose proof (four_pos j). lia.
Qed.
