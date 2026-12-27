(* 8 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e106_to_e194_cut e115_to_e362_gate e126_to_e402_gate e17_to_f74_low e184_to_e227_upper
 e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e610_mature e234_to_h08_back
 e239_to_e506_start e246_to_h10_exit e343_to_e695_law e354_to_e484_width e354_to_e490_anchor e362_to_e363_upper e365_to_e491_fund e36_to_e78_old
 e480_to_e487_window e491_to_e706_join e492_to_e500_up e493_to_e497_balance e494_to_e499_train e495_to_e498_late e496_extra_to_relay e499_to_e512_hit
 e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e407_stack.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e398_chain.
Import List lin3e371_end lin3e213_train lin3e213_contact lin3e359_return lin3e214_end lin3e240_guard lin3e93_sweep.
Lemma debt_nonnegative q p d :
 scales4 q p -> (2*d<3*p4 q)%Z ->
 (0<=debtR (endHeight q p) (endValue q p d))%Z.
Proof.
 intros (P & Scale) D.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p d ltac:(lia) ltac:(unfold value;lia)) as U.
 pose proof (four_pos (p+q)). pose proof (four_pos (S (endHeight q p))).
 unfold debtR,endValue,dvValue. lia.
Qed.
End lin3e398_chain.

Module lin3e407_train.
Import List lin3e35_kap lin3e36_res lin3e36_resK lin3e203_ret lin3e356_width lin3e9_inv lin3e20_zone lin3e115_entry lin3e361_train lin3e361_end
 lin3e361_zero lin3e360_open lin3e359_end lin3e362_room lin3e362_gate lin3e359_size lin3e365_budget lin3e365_start lin3e365_anchor lin3e220_front
 lin3e220_merge lin3e222_child lin3e222_values lin3e213_pair lin3e365_merge lin3e365_bound lin3r_rules lin3r_round lin3e365_odd lin3e407_stack
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem stack_budget_tag m Fb R d lim src :
 5<=i0K (S m+2) -> regular_stack_tag m Fb R d lim src ->
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists v h, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
 src -[tm]->+ start4_at m Fb R v h.
Proof.
 intros J (c & x & y & u & b & v & h & C & D & Y & _ & U & _ & A & E & (V & G) & Run) ka p q.
 assert (K:3<=ka) by (unfold ka;lia).
 assert (P:10<=p) by (unfold p;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 fold ka p q in C,D,Y,U,A,E,V,G,Run. fold ka in J.
 pose proof (proj2 (regular_supply ka 0 c x y K ltac:(lia) C D Y)) as L.
 pose proof (initial_budget p u (pair_width ka 2) _ P (proj2 U) (early_width ka 2 K ltac:(lia)) L) as T.
 pose proof (returned_bound p _ P A) as F. fold q in F,T.
 exists v,h. split;[split;[clear - E V T F;lia|exact G]|exact Run].
Qed.
End lin3e407_train.

Module lin3e407_ledger.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e203_ret lin3e209_supply lin3e216_room lin3e213_train lin3e115_entry lin3e361_zero lin3e359_end
 lin3e362_gate lin3e222_child lin3e222_guard lin3e365_bound lin3e362_room lin3e366_join lin3e220_front lin3e370_mass lin3e370_limit lin3e407_train
 lin3e407_stack lin3e105_skel lin3e366_drop lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bill_mod z p I : (billD z (valueD p I) mod 4=0)%Z.
Proof. unfold billD,valueD. rewrite p4S'. lia. Qed.
End lin3e407_ledger.

Module lin3e606_debit.
Import lin3e529_send lin3e529_rows lin3e529_join lin3e407_ledger lin3e359_return lin3e371_end lin3e214_end lin3e213_train lin3e203_ret lin3e366_train
 lin3e279_rows.
Lemma price_mod ds ss r e :
 (snd (quote ds ss r e) mod 4=0)%Z.
Proof.
 revert ss r. induction ds as [|d t IH];intros ss r;[reflexivity|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try reflexivity.
 destruct t as [|d1 t].
 - cbn [quote pricePair snd]. apply bill_mod.
 - apply IH.
Qed.
Lemma fresh_mod q p d :
 (debtR (endHeight q p) (endValue q p d) mod 4=0)%Z.
Proof. unfold debtR,endValue,dvValue. rewrite fourS. lia. Qed.
Lemma gap_mod g f cost :
 (Z.of_nat g=Z.of_nat f-cost)%Z -> (cost mod 4=0)%Z -> g mod 4=f mod 4.
Proof. intros H C. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. lia. Qed.
Lemma back_mod ds ss r e f :
 (2*power (sizeD (child_size ds) (e-2))<=Z.of_nat f)%Z ->
 fundedResult ds ss r e ->
 Z.to_nat (Z.of_nat f-snd (quote ds ss r e)) mod 4=f mod 4.
Proof.
 intros F (_ & C). eapply gap_mod;[|exact (price_mod ds ss r e)].
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
End lin3e606_debit.

Module lin3e607_stack.
Import List lin3e203_ret lin3e20_zone lin3e213_pair lin3e222_child lin3e222_values lin3e359_end lin3e35_kap lin3e360_open lin3e361_end lin3e361_train
 lin3e361_zero lin3e365_bound lin3e365_merge lin3e365_odd lin3e480_early lin3e485_clock lin3e485_same lin3e486_cross lin3e487_bound lin3e489_up
 lin3e490_anchor lin3e490_max lin3e490_ten lin3e9_inv lin3e134_tok lin3r_rules lin3r_round lin3e194_cut lin3e209_supply lin3e213_train lin3e216_room
 lin3e222_guard lin3e366_drop lin3e366_join lin3e370_limit lin3e480_prices lin3e490_post lin3e491_mass lin3e407_stack lin3e407_train lin3e407_ledger
 lin3e366_train lin3e93_sweep.
Definition tag_odd m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 let l:=from_index m Fb 12 in let g:=gap_at_six ka in let w:=reserve10 ka in
 exists v h c b, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
 saved ka v c b /\
 let t:=remainE (PK ka) g b in let r:=suffix12 m R h in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t)<=Z.of_nat v)%Z /\
 exists s n, childNumbers ka 10 3 w s n /\
 let dst:=ascent ka l (kept_at ka 10) s n t r in
 src -[tm]->+ dst /\
 oddStop (above ka) s n (N.of_nat (afterChild ka t)) (ls l (btoks (kept_at ka 10))) r dst.
Theorem preserve_odd m Fb R d lim src : 6<=S m+2 ->
 regular_stack_tag m Fb R d lim src -> tag_odd m Fb R d lim src.
Proof.
 intros K Start. set (ka:=S m+2) in *. assert (H:3<=ka) by lia.
 pose proof (proj1 (fits_open ka K)) as J.
 destruct (stack_budget_tag m Fb R d lim src J Start) as (v & h & ((Lo & Hi) & Far) & Run).
 destruct (save_both m Fb R v h K Lo) as (c & b & X & Next).
 destruct (saved_merge m Fb R v h c b K X) as (W & rho & n & Paid & Step).
 fold ka in Lo,Hi,Far,X,W,Paid,Step.
 pose proof X as (_ & _ & _ & F & _ & _ & L).
 set (t:=remainE (PK ka) (gap_at_six ka) b) in *.
 assert (Y0:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia). rewrite Y0 in L.
 destruct (climb_fixed ka (from_index m Fb 12) (kept_at ka 10) t (suffix12 m R h) rho n K W Paid F L)
  as (G & s & z & Num & Up).
 pose proof (test_bound _ K F) as Limit.
 pose proof (proj2 (falls_all _ K F)) as Y.
 pose proof (saved_ceiling ka v c b H J X) as Room. fold t in Room.
 pose proof (available ka v H Hi) as U.
 exists v,h,c,b. split;[exact (conj (conj Lo Hi) Far)|]. split;[exact X|].
 split;[exact (conj G Room)|]. exists s,z. split;[exact Num|]. split.
 - eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Next|].
   eapply progress_trans;[exact Step|exact Up].
 - apply (next_stop _ _ _ _ _ _ _ _ _ _ H Num (conj Y Limit)).
   rewrite nat_N_Z. exact (Z.le_trans _ _ _ Room U).
Qed.
Definition tag_saved m Fb R d lim src :=
 let ka:=S m+2 in let z:=depthD ka in
 exists y f, (p4 (S z)<=Z.of_nat y<=120*p4 z /\ tagged lim (d-power (next_size (P0K ka))-power z) f)%Z /\
 src -[tm]->+ post_saved m Fb R y f.
Theorem preserve_saved m Fb R d lim src :
 let ka:=S m+2 in
 6<=ka ->
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z ->
 tag_odd m Fb R d lim src -> tag_saved m Fb R d lim src.
Proof.
 intros ka K6 Budget (v & h & c & b & ((_ & Hi) & (Far & BoundH) & Tag) & X & (_ & Cap) & s & n & T & Run & Hit & M & W & Q & Path).
 assert (K:3<=ka) by (unfold ka;lia).
 fold ka in Hi,Far,BoundH,X,T.
 pose proof X as (_ & _ & _ & Space & _).
 pose proof (falls_all ka K6 Space) as (Pos & _).
 pose proof (four_pos (PK ka)).
 pose proof (proj2 (early_price ka 10 3 K6 ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as A.
 fold ka in Cap.
 pose proof (compare_p4 (S (S (next_size (P0K ka)))) (above ka)
   ltac:(unfold above,childWidth,PK,next_size,end_size,tsize;lia)) as Scale.
 rewrite fourS in Scale. pose proof (four_pos (S (next_size (P0K ka)))).
 pose proof (ascent_band ka 10 (reserve10 ka) s n (N.of_nat (afterChild ka (remainE (PK ka) (gap_at_six ka) b)))
   K A ltac:(clear - Pos H;lia) T ltac:(clear - Scale Hi Cap H0;lia)) as Bound.
 destruct Hit as (_ & _ & Small & _).
 rewrite (shapeD m R h) in Path,Run.
 destruct (train_return (above ka) (spanD ka) _ W _ h (scalesD ka) M Q
   ltac:(clear - Budget Far;unfold depthD in Budget;lia)) as (((L & U) & E) & Step).
 match type of Path with _ -[_]->* cfgS _ _ ?l ?j _ =>
 destruct (Step l j R) as (y & (Y & Exact) & Move);
 pose proof (return_limit _ _ _ _ _ j (scalesD ka) M Q Small
   ltac:(eapply Z.le_trans;[|exact Bound];apply Nat2Z.inj_le;apply Nat.le_sub_l)) as Max end.
 rewrite (Nat2N.id (lin3e194_cut.remGap _ _)) in Exact.
 rewrite Nat2N.id in Move,Path. rewrite Nat2N.id in Move.
 match type of E with Z.of_nat ?f = _ => exists y,f end. split.
 - split;[split;[exact Y|clear - Max Exact;unfold depthD;unfold ka in *;rewrite Exact;exact Max]|]. unfold depthD. fold ka. match type of E with _=(_-lin3e366_drop.billD ?z0 (valueD ?p0 ?I0))%Z =>
   pose proof (bill_mod z0 p0 I0) as Zero end.
   unfold tagged. clear - E Far U BoundH L Tag Zero. unfold ka in *. lia.
 - eapply progress_evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|exact Move].
Qed.
End lin3e607_stack.

Module lin3e607_joinv.
Import lin3r_rules lin3e491_fund lin3c3_marker lin3e137_cnt lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e223_token
 lin3e359_end lin3e35_kap lin3e360_open lin3e366_join lin3e367_join lin3e370_initial lin3e486_front lin3e490_place lin3e490_post lin3e494_join
 lin3e213_pair lin3e222_child lin3e222_pair lin3e223_cycle lin3e492_up lin3e494_cycle lin3e494_front lin3e496_join lin3e223_eight lin3e223_lower
 lin3e223_return lin3e224_rear lin3e496_relay lin3e497_join lin3e224_class lin3e495_res lin3e497_up lin3e92_inv lin3e224_cross lin3e224_merge
 lin3e498_band lin3e498_merge lin3e498_range lin3e498_window lin3e83_law lin3e92_crossz lin3e607_stack lin3e93_sweep.
Definition within (lim:Z*Z) f :=
 (Z.of_nat f<=fst lim /\ Z.of_nat f mod 4=snd lim)%Z.
Definition tag_join n Fb R d lim src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, within lim f /\ let g:=cycleRear ka 12 1 W in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=mk6 *> end_train z f R in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 highBand ka (balanced ka (remT ka 12 3)) /\
 exists rho b, highPaid ka (balanced ka (remT ka 12 3)) rho b /\
 src -[tm]->+ highState ka (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) y r rho b.
Theorem preserve_join n Fb R d lim src :
 6<=level n -> tag_saved (S n) Fb R d lim src -> tag_join n Fb R d lim src.
Proof.
 intros K (y0 & f & (B0 & (Far & Max) & Tag) & Start).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 fold ka in B0,Far. fold z in B0,Far.
 pose proof (paid_range ka y0 _ K (proj1 (wideD ka)) B0) as Y.
 pose proof (return_room ka y0 (proj1 B0)) as U.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
 change (4096<=p4 (upperP ka))%Z in O.
 set (k:=y0-2). assert (A:y0=k+2) by (unfold k;lia).
 set (W:=lowerGap ka 12 1 (N.of_nat y0)).
 assert (Run:src -[tm]->+ three_paid ka 12 (from_index (S n) Fb 14) W (mk6 *> end_train z f R)).
 { unfold W,z.
 rewrite A in U,Start |- *.
 destruct (place_three ka 10 (from_index (S n) Fb 14) k (end_train (depthD ka) f R)
   K ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & Path).
 assert (J:from_index (S n) Fb 12=two_in ka 10 (from_index (S n) Fb 14)).
 { unfold from_index. replace (cntA (S n) false-12) with (S (S (cntA (S n) false-14)))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));(clear - H O U k ka; lia)). reflexivity. }
 unfold post_saved in Start. rewrite J in Start. eapply progress_trans;[exact Start|exact Path].
 }
 clear Start U O A. unfold W in Y. fold W in Y. fold z in Y. pose proof Y as Amount. destruct Y as (L & Hi).
 assert (D:S (S (sizeM ka))<=z).
 { pose proof (proj1 (wideD ka)) as V. fold z in V. unfold upperP,Pnx in V.
   unfold sizeM,PEof. lia. }
 set (r:=mk6 *> end_train z f R) in *.
 set (l:=from_index (S n) Fb 20).
 rewrite peel_three in Run.
 destruct (early_cycle ka 12 1 W l r z ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D L)
   as ((B & E) & (T & A) & rho & m & M & Go).
 destruct (cycle_ascent ka _ rho m _ l (stripe ka 18 3) r ltac:(lia) B M E T)
    as (Sign & s & x & C & Last).
 pose proof (progress_trans _ _ _ _ Go Last) as Step20.
 unfold l,r in Step20.
 rewrite peel_four in Step20,Run.
 destruct (through_relay ka 12 1 s x (cycleRear ka 12 1 W) (from_index (S n) Fb 28)
    (mk6 *> end_train z f R) z K ltac:(lia) ltac:((clear - K ka; lia)) ltac:((clear; lia)) C (proj1 (wideD ka)) A)
  as (Y1 & (L1 & G1) & (H1 & D1) & rho1 & b1 & Pay & Path).
 clear D L T A E M B. rename D1 into D. rename Y1 into Y.
 set (a:=newGap ka 20 3 s x) in *.
 set (r1:=nextRear ka (upperRemainder ka s (cycleRear ka 12 1 W)) (mk6 *> end_train z f R)) in *.
 destruct (second_ascent ka (produced ka 20 3) rho1 b1 a (from_index (S n) Fb 28)
    (stripe ka 26 5) r1 K L1 Pay G1 H1) as (_ & u & v & V & Rise).
 destruct (relay_balance ka 12 1 s x u v K ltac:((clear - K ka; lia)) C V) as (E & H).
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 assert (L:4100<=y).
 { pose proof (proj1 (wideD ka)) as J. fold z in J.
   pose proof (compare_p4 7 z ltac:(unfold upperP,Pnx in J;(clear - J ka z; lia))) as F.
   change (16384<=p4 z)%Z in F. clear - Y F. lia. }
 pose proof (early_band ka 12 1 K ltac:(unfold expOK;(clear; lia)) ltac:((clear - K ka; lia))) as B.
 set (h:=ka+extra ka).
 assert (T:2*S h<=P0K ka).
 { unfold h. pose proof (extra_limits ka). pose proof (pK_big ka ltac:((clear - K ka; lia))).
   unfold pK in *. (clear - H0 H2 K ka; lia). }
 specialize (H (S h) T). rewrite p4_eq in H.
 destruct (moving_merge ka (from_index (S n) Fb 28) (stripe ka 26 5) u v a y r h (ka+5)
   (upper_res ka 12 1 (S h)) ltac:((clear - K ka; lia)) (proj1 V) L (eq_ind_r (highBand ka) B E)
   H (choose_high ka K)) as (rho2 & b & Paid & Step).
 change (12+8) with 20 in E. fold a in E. rewrite E in Paid.
 exists f,W,s,x,u,v. split;[exact (conj Max Tag)|]. split;[exact (conj Far (conj (proj1 Amount) Hi))|]. split;[exact C|]. split;[exact V|].
 split;[exact Y|]. split;[exact D|]. split;[exact B|]. exists rho2,b. split;[exact Paid|].
 eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Step20|]. eapply progress_trans;[exact Path|].
 eapply progress_trans;[exact Rise|exact Step].
Qed.
End lin3e607_joinv.

Module lin3e607_train.
Import lin3r_rules lin3e499_train lin3c3_marker lin3e203_ret lin3e216_room lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_return lin3e224_class
 lin3e224_cross lin3e224_rear lin3e225_contact lin3e225_short lin3e227_above lin3e359_end lin3e359_return lin3e35_kap lin3e360_open lin3e366_join
 lin3e371_drain lin3e371_end lin3e371_tower lin3e494_front lin3e498_band lin3e499_contact lin3e92_inv lin3e398_chain lin3e240_guard lin3e607_joinv
 lin3e606_debit lin3e93_sweep.
Definition tag28 n Fb R d lim src :=
 let ka:=level n in let z:=depthD ka in let e:=throughD ka z in
 let b:=balanced ka (remT ka 12 3) in
 exists f W s x u v j h, within lim h /\
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 smallTrain ka z y f /\ highBand ka b /\
 (p4 (S e)<=Z.of_nat j /\ Z.of_nat f-power e<=Z.of_nat h /\
 Z.of_nat j=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) /\
 Z.of_nat h=Z.of_nat f-debtR e (endValue (qHigh ka) z (upperDebt ka b y)))%Z /\
 src -[tm]->+ underToken (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) j (trainE e h R).
Theorem preserve_return n Fb R d lim src : 6<=level n -> towerBudget (level n) d ->
 tag_join n Fb R d lim src -> tag28 n Fb R d lim src.
Proof.
 intros K Budget (f & W & s & x & u & v & Max & Far & C & V & Y & _ & B & rho & a & Paid & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 set (l:=from_index (S n) Fb 28) in *. set (xs:=stripe ka 26 5) in *.
 set (b:=balanced ka (remT ka 12 3)) in *.
 pose proof (saved_train ka W s x f d K Budget (proj1 Far) (proj2 (proj2 Far)) C (proj1 Y)) as S0'.
 fold y z in S0'. pose proof S0' as (Z0 & (L & H) & Low & Cap & Fund).
 assert (J:4100<=y).
 { pose proof (compare_p4 8 z ltac:(lia)) as Q. change (65536<=p4 z)%Z in Q. clear - Low Q. lia. }
 destruct (contact_band ka z b y rho a l xs (bigToken u v) (mk6 *> end_train z f R)
    ltac:(clear - K ka;lia) L B Paid ltac:(clear - J y;lia) Cap) as (Debt & Ready & Contact).
 destruct (train_stop (qHigh ka) z _ _ (highLeft l xs (bigToken u v)) f R Z0
   ltac:(lia) Debt Ready Fund) as (j & h & (A & Eq & T & F) & Last).
 exists f,W,s,x. exists u,v,j,h. split.
 { pose proof (debt_nonnegative (qHigh ka) z (upperDebt ka b y) ltac:(unfold scales4;(clear - H L Z0 ka z;lia)) (proj2 Debt)) as D0.
   unfold within in *. pose proof (fresh_mod (qHigh ka) z (upperDebt ka b y)) as Mod.
   clear - D0 F Max Mod. lia. }
 split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact S0'|]. split;[exact B|]. split;[exact (conj A (conj T (conj Eq F)))|].
 eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Contact|exact Last].
Qed.
End lin3e607_train.

Module lin3e607_rise.
Import lin3r_rules lin3e500_join lin3e221_loop lin3e500_amount lin3e500_price lin3e137_cnt lin3e216_room lin3e366_join lin3e371_drain lin3e607_train
 lin3e500_rise lin3e501_rule lin3e607_joinv lin3e93_sweep.
Theorem tag_input n Fb R d lim src :
 6<=level n -> tag28 n Fb R d lim src ->
 let ka:=level n in
 amount_ok ka 20 3 /\
 exists j h, within lim h /\ saved_budget ka j h d /\ src -[tm]->+ saved_input n Fb R 20 3 j h.
Proof.
 intros K (f & W & s & x & u & v & j & h & Max & (Far & _) & _ & C & Small & B & (J & H & V & _) & Path) ka.
 fold ka in K,C,Far,J,H,V,Small,B,Path.
 split;[exact (amount_from_child ka 20 3 u v K ltac:(lia) C)|].
 exists j,h. split;[exact Max|]. split.
 - unfold saved_budget. cbv zeta. split;[split;[exact J|]|clear - H Far;lia].
   rewrite V. exact (train_price _ _ _ _ _ K Small B).
 - unfold saved_input. rewrite (saved_exact ka 20 3 u v K ltac:(lia) C) in Path. exact Path.
Qed.
Theorem tag_rise n Fb R d lim src : 6<=level n ->
 tag28 n Fb R d lim src ->
 exists j h,within lim h /\ saved_budget (level n) j h d /\ saved_rise n Fb R 20 3 j h src.
Proof.
 intros K H. destruct (tag_input n Fb R d lim src K H) as (A & j & h & Max & F & Path).
 set (ka:=level n) in *.
 assert (J:3<=j).
 { destruct F as ((Q & _) & _).
   pose proof (compare_p4 1 (S (throughD ka (depthD ka))) ltac:(lia)) as B.
   change (4<=p4 (S (throughD ka (depthD ka))))%Z in B. clear - Q B. lia. }
 assert (L:20+16<=cntA (S n) false)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 exists j,h. split;[exact Max|]. split;[exact F|].
 pose proof (pay_saved n Fb R 20 3 j h src K ltac:(lia) ltac:(lia) ltac:(lia) L (proj1 A) J
   (progress_evstep _ _ _ Path)) as Paid.
 destruct (first_tests (level n) 2 K ltac:(lia)) as [U W].
 exact (rise_saved n Fb R 20 3 j h src 7 K ltac:(lia) ltac:(lia) U W A Paid).
Qed.
End lin3e607_rise.
