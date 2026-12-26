From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e34_tr lin3e42_fast lin3e772_index lin3e227_upper lin3e230_cost lin3e288_reserve lin3e318_three lin3e41_tow lin3e525_tick lin3e565_seed lin3e565_tail lin3e566_stream lin3e566_weight lin3e570_row lin3e570_slots
 lin3e570_ready lin3e583_block lin3e647_price lin3e666_tail lin3e672_lean lin3e674_clock lin3e729_caller lin3e729_row lin3e766_view lin3e767_fund lin3e767_resume lin3e768_prior
 lin3e769_ready lin3e771_paid lin3e771_resume lin3e771_retry lin3e772_rich lin3e774_inside lin3e774_resume lin3e774_single lin3f34_rows lin3f27_link.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
From L3 Require Import lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_row lin3e647_price.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xu8_visit (stage lin3xu8, ROWGEN): A ROW MET AT AN EVEN UNPAID DATE, ANY ROW.  No level and no base definition in any statement: a row is (d,r), a visit state A.
   The scout (work/lin3xu8/sim/scout.py, every price up to the limit of trainPrice) found no third mechanism: at u = 2 mod 4 the row is spent (train_single), at u = 0 mod 4 the
   row carries one more visit into the row above it (train_pair).  The two theorems below are those two laws read off a returned row; the rest are the numbers they need.
   spent_visit : u = 2 mod 4, price over the ceiling and under the toll, trainPrice, room for the merge  -> the row is (S u, paidFields), the rows above untouched
   carry_visit : u = 0 mod 4, the same and the slot ready, the row above walks one more visit           -> the row is (S u, extraFields), the rows above as that walk left them
   above_more  : a row paid at its deadline m takes one more visit (its deadline becomes S m)
   spent_room  : the room for the merge, from the row's gap being rich *)
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation tollL := lin3e227_upper.tollL.
Theorem spent_visit A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in let g:=lin3e767_fund.slotFee d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 lin3e774_inside.trainPrice d x -> (lin3e34_tr.MRof P x<=Z.of_N g-4)%Z ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (rowRuns d r (S u) m (lin3f34_rows.paidFields P x g) R) m [] dst.
Proof.
 intros P x g Flex Walk Lt Ph Ready Price Band Room Start (Pres & View & Tail).
 rewrite (lin3e767_fund.phase_one d r u Ph) in View.
 destruct (lin3e774_single.train_single A d r i u m z R c _ g Flex Walk Lt Ready Price Band Room Start Pres View) as (dst & Run & Out).
 rewrite Tail in Out. cbn [runsZ] in Out.
 assert (E:u mod 2=0) by (rewrite Ph;unfold lin3e565_seed.thirdDate;set (q:=lin3e565_tail.thirdLength u);replace (S (9+4*q)) with ((2*q+5)*2) by lia;apply Nat.Div0.mod_mul).
 rewrite (lin3f34_rows.paid_row d r u m g R E) in Out. exists dst. exact (conj Run Out).
Qed.
Theorem carry_visit A d r i u m R z c U :
 let P:=dP d in let x:=rowPrice d r u in let h:=lin3e565_tail.thirdLength u in let t:=lin3e565_seed.thirdDate h in
 let g:=lin3e570_slots.feeAt d r t in let gf:=lin3e570_slots.savedAt d r t (lin3e566_stream.rowGap d r h) in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> u=t+3 -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 lin3e774_inside.trainPrice d x -> lin3e769_ready.slotReady P x g -> (0<=lin3e230_cost.thirdGap P gf)%Z ->
 lin3e672_lean.walks (Pnx P) (lin3e525_tick.further P x g gf) [] R [] U ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (rowRuns d r (S u) m (lin3f34_rows.extraFields P x g) U) m [] dst.
Proof.
 intros P x h t g gf Flex Walk Lt Ph Ready Price Band Slot Room Child Start (Pres & View & Tail).
 rewrite (lin3e768_prior.phase_three d r u Ph) in View.
 destruct (lin3e774_resume.train_pair A d r i u m z R c _ g gf U Flex Walk Lt Ready Price Band Slot Room Tail Child Start Pres View) as (dst & Run & Out).
 assert (E:u mod 2=0) by (rewrite Ph;unfold t,lin3e565_seed.thirdDate;replace (9+4*h+3) with ((2*h+6)*2) by lia;apply Nat.Div0.mod_mul).
 rewrite (lin3f34_rows.extra_row d r u m g U E) in Out. exists dst. exact (conj Run Out).
Qed.
Theorem above_more d r i u m T x :
 lin3e318_three.rapid d -> priceStop d r m u -> readyRow d r i u (S m) -> u<=m ->
 (tollL (dP d)<=rowPrice d r m)%Z -> x=rowIn d r m ->
 lin3e672_lean.walks (dP d) x [] (lin3e766_view.retryRow d r u m T) [] (lin3e766_view.retryRow d r u (S m) T).
Proof.
 intros Rap Stop Ready J Price ->.
 exact (lin3e771_retry.retry_more d r i u m T (lin3e771_retry.extend_stop d r m u Rap Stop Price) Ready J Price).
Qed.
Theorem spent_room d r u :
 let h:=lin3e565_tail.thirdLength u in let P:=dP d in
 lin3e42_fast.RegA P -> lin3e583_block.routePaid d r h -> (0<=rowPrice d r (lin3e565_seed.thirdDate h))%Z ->
 (lin3e772_index.chargeAt P (rowPrice d r u)<=24*4^Z.of_nat P)%Z ->
 (lin3e34_tr.MRof P (rowPrice d r u)<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 intros h P R A V C. unfold lin3e767_fund.slotFee. cbv zeta. fold h.
 exact (lin3e772_rich.full_paid P _ _ _ R (lin3e583_block.route_rich d r h R A) V C).
Qed.
