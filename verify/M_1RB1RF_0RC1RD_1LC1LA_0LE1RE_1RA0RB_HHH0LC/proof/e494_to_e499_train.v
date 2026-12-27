(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e206_to_e742_upper e208_to_e371_end
 e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e610_mature e232_to_e493_land e239_to_e506_start e30_to_e40_chk
 e354_to_e490_anchor e365_to_e491_fund e38_to_e772_index e492_to_e500_up e493_to_e497_balance e495_class_to_class e495_to_e498_late
 e496_extra_to_relay e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e225_gap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e494_join.
Import lin3r_rules lin3e35_kap lin3e137_cnt lin3c3_marker lin3e359_end lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain
 lin3e221_loop lin3e91_chain lin3e486_front lin3e220_choice lin3e222_guard lin3e20_zone lin3e213_pair lin3e222_child lin3e222_values lin3e223_place
 lin3e203_ret lin3e491_fund lin3e370_initial lin3e494_cycle lin3e494_front lin3e492_up lin3e223_cycle lin3e222_pair lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid20 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x, let g:=cycleRear ka 12 1 W in let w:=produced ka 12 1 in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka 12 3) /\
 (p4 z<=2*Z.of_nat (afterChild ka g) /\ 0<signedM ka 18 5 w)%Z /\
 childNumbers ka 18 5 w s x /\
 src -[tm]->+ ascent ka (from_index (S n) Fb 20) (stripe ka 18 3) s x g
   (mk6 *> end_train z f R).
Lemma peel_three n Fb : let ka:=level n in
 from_index (S n) Fb 14 =
 two_in ka 12 (two_in ka 14 (two_in ka 16 (from_index (S n) Fb 20))).
Proof.
 intro ka. unfold from_index.
 replace (cntA (S n) false-14) with (S (S (S (S (S (S (cntA (S n) false-20)))))))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
Theorem funded_cycle n Fb R d src : 6<=level n ->
 funded14 n Fb R d src -> paid20 n Fb R d src.
Proof.
 intros K (f & W & (Far & L & U) & Run).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 assert (D:S (S (sizeM ka))<=z).
 { pose proof (proj1 (wideD ka)) as V. fold z in V. unfold upperP,Pnx in V.
   unfold sizeM,PEof. lia. }
 set (r:=mk6 *> end_train z f R) in *.
 set (l:=from_index (S n) Fb 20).
 rewrite peel_three in Run.
 destruct (early_cycle ka 12 1 W l r z ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D L)
   as ((B & E) & (T & A) & rho & m & M & Go).
 destruct (cycle_ascent ka _ rho m _ l (stripe ka 18 3) r ltac:(lia) B M E T)
    as (Sign & s & x & N & Last).
 exists f,W,s,x. split;[exact (conj Far (conj L U))|].
 split;[exact (conj B E)|]. split;[exact (conj A Sign)|]. split;[exact N|].
 eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Go|exact Last].
Qed.
Theorem regular_twenty n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 paid20 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. apply funded_cycle;[exact K|].
 exact (funded_open n gd R e ltac:(lia) D G).
Qed.
End lin3e494_join.

Module lin3e496_join.
Import lin3r_rules lin3e35_kap lin3e137_cnt lin3c3_marker lin3e359_end lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain
 lin3e221_loop lin3e91_chain lin3e220_merge lin3e222_guard lin3e222_child lin3e223_place lin3e203_ret lin3e370_initial lin3e494_front lin3e223_cycle
 lin3e222_pair lin3e494_join lin3e496_relay lin3e223_lower lin3e223_return lin3e223_eight lin3e224_rear lin3e38_cyc lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x, let g:=cycleRear ka 12 1 W in let w:=produced ka 20 3 in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=nextRear ka y (mk6 *> end_train z f R) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\ carryData ka 12 1 s x /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka 20 5) /\
 (ccUK ka<=Z.of_nat a /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 exists rho b, paidM ka 26 7 rho b /\
 src -[tm]->+ mergedM ka (from_index (S n) Fb 28) (stripe ka 26 5) w (olderGap ka a r) rho b.
Lemma peel_four n Fb :
 from_index (S n) Fb 20 = four_pairs (level n) 12 (from_index (S n) Fb 28).
Proof.
 unfold from_index.
 replace (cntA (S n) false-20) with (8+(cntA (S n) false-28))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
Theorem second_paid n Fb R d src : 6<=level n ->
 paid20 n Fb R d src -> paid28 n Fb R d src.
Proof.
 intros K (f & W & s & x & Far & _ & (L & _) & C & Run).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 rewrite peel_four in Run.
 destruct (through_relay ka 12 1 s x (cycleRear ka 12 1 W) (from_index (S n) Fb 28)
    (mk6 *> end_train z f R) z K ltac:(lia) ltac:(lia) ltac:(lia) C (proj1 (wideD ka)) L)
  as (U & G & P & rho & b & Pay & Path).
 exists f,W,s,x. split;[exact Far|]. split;[exact C|]. split;[exact U|].
 split;[exact G|]. split;[exact P|]. exists rho,b. split;[exact Pay|].
 eapply progress_trans;[exact Run|exact Path].
Qed.
Theorem regular_relay n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 paid28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (second_paid n _ _ _ _ K (regular_twenty n gd R e K D G)).
Qed.
End lin3e496_join.

Module lin3e497_join.
Import lin3r_rules lin3e35_kap lin3c3_marker lin3e359_end lin3e92_inv lin3e9_unit lin3e480_early lin3e360_open lin3e358_entry lin3e366_join
 lin3e371_drain lin3e221_loop lin3e91_chain lin3e222_child lin3e223_place lin3e203_ret lin3e224_class lin3e494_front lin3e223_cycle lin3e222_pair
 lin3e223_lower lin3e223_return lin3e223_eight lin3e224_rear lin3e496_join lin3e497_up lin3e497_norm lin3e497_balance lin3e495_class lin3e495_res
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem relay_balance ka i t s x u v :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 carryData ka i t s x -> carryData ka (i+8) (S (S t)) u v ->
 let a:=newGap ka (i+8) (S (S t)) s x in
 let B:=Z.of_nat (afterChild ka a)-Z.of_N (bOf (above ka) u) in
 B=balanced ka (remT ka i (2+t)) /\
 forall w, (2*w<=P0K ka)%nat -> B mod p4 w=upper_res ka i t w.
Proof.
 intros K H A C a B.
 assert (E:B=balanced ka (remT ka i (2+t))).
 { unfold B,a. rewrite (direct_balance ka i t (i+8) (S (S t)) s x u v K ltac:(lia) ltac:(lia) A C).
   unfold balanced. rewrite (shift_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)). reflexivity. }
 split;[exact E|]. intros w W. rewrite E. apply upper_residue;try lia. unfold shift_exp. lia.
Qed.
Local Open Scope nat_scope.
Definition raised28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, let g:=cycleRear ka 12 1 W in
 let y:=upperRemainder ka s g in let a:=newGap ka 20 3 s x in
 let r:=nextRear ka y (mk6 *> end_train z f R) in
 let B:=(Z.of_nat (afterChild ka a)-Z.of_N (bOf (above ka) u))%Z in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka a))%Z /\
 B=balanced ka (remT ka 12 3) /\
 (forall w, 2*w<=P0K ka -> (B mod p4 w)%Z=upper_res ka 12 1 w) /\
 src -[tm]->+ ascent ka (from_index (S n) Fb 28) (stripe ka 26 5) u v a r.
Theorem second_rise n Fb R d src : 6<=level n ->
 paid28 n Fb R d src -> raised28 n Fb R d src.
Proof.
 intros K (f & W & s & x & Far & C & U & (L & G) & (H & D) & rho & b & M & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (a:=newGap ka 20 3 s x) in *.
 set (r:=nextRear ka (upperRemainder ka s (cycleRear ka 12 1 W)) (mk6 *> end_train z f R)) in *.
 destruct (second_ascent ka (produced ka 20 3) rho b a (from_index (S n) Fb 28)
    (stripe ka 26 5) r K L M G H) as (_ & u & v & V & Rise).
 destruct (relay_balance ka 12 1 s x u v K ltac:(lia) C V) as (E & T).
 exists f,W,s,x,u,v. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact U|]. split;[exact D|]. split;[exact E|]. split;[exact T|].
 eapply progress_trans;[exact Path|exact Rise].
Qed.
Theorem regular_rise n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 raised28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (second_rise n _ _ _ _ K (regular_relay n gd R e K D G)).
Qed.
End lin3e497_join.

Module lin3e498_window.
Import List lin3e223_place Znumtheory Zpow_facts lin3e495_res lin3e498_cross lin3e498_num lin3e38_win lin3e498_range lin3e498_late.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem choose_high ka :
 6<=ka -> let h:=ka+extra ka in
 highWindow ka h (ka+5) (upper_res ka 12 1 (S h)).
Proof.
 intros K h. destruct (le_dec 45 ka) as [L|L].
 - assert (F:extra ka=5).
   { unfold extra. rewrite (proj2 (Nat.eqb_neq ka 16) ltac:(lia)),
     (proj2 (Nat.eqb_neq ka 13) ltac:(lia)),
     (proj2 (Nat.eqb_neq ka 20) ltac:(lia)),
     (proj2 (Nat.eqb_neq ka 24) ltac:(lia)). reflexivity. }
   unfold h. rewrite F. replace ka with (ka-45+45) by lia.
   replace (ka-45+45+5) with (ka-45+50) by lia. apply late_high.
 - apply (proj1 (high_numeric ka 12 1 h K
     ltac:(unfold h,upperP;pose proof (P2_ka ka ltac:(lia));pose proof (extra_limits ka);lia))).
   apply short_cases. lia.
Qed.
End lin3e498_window.

Module lin3e498_join.
Import lin3r_rules lin3e35_kap lin3c3_marker lin3e216_room lin3e359_end lin3e83_law lin3e92_inv lin3e92_crossz lin3e480_early lin3e360_open
 lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e20_zone lin3e222_child lin3e223_place lin3e203_ret lin3e370_initial
 lin3e224_class lin3e494_front lin3e223_cycle lin3e223_return lin3e223_eight lin3e224_rear lin3e495_res lin3e497_join lin3e498_window lin3e498_range
 lin3e498_band lin3e498_merge lin3e224_cross lin3e224_merge lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition joined28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, let g:=cycleRear ka 12 1 W in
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
Theorem first_high n Fb R d src : 6<=level n ->
 raised28 n Fb R d src -> joined28 n Fb R d src.
Proof.
 intros K (f & W & s & x & u & v & Far & C & V & Y & D & E & H & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (a:=newGap ka 20 3 s x) in *.
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 set (r:=mk6 *> end_train z f R) in *.
 assert (L:4100<=y).
 { pose proof (proj1 (wideD ka)) as J. fold z in J.
   pose proof (compare_p4 7 z ltac:(unfold upperP,Pnx in J;lia)) as F.
   change (16384<=p4 z)%Z in F. clear - Y F. lia. }
 pose proof (early_band ka 12 1 K ltac:(unfold expOK;(clear;lia)) ltac:(clear - K ka;lia)) as B.
 set (h:=ka+extra ka).
 assert (T:2*S h<=P0K ka).
 { unfold h. pose proof (extra_limits ka). pose proof (pK_big ka ltac:(lia)).
   unfold pK in *. lia. }
 specialize (H (S h) T). rewrite p4_eq in H.
 destruct (moving_merge ka (from_index (S n) Fb 28) (stripe ka 26 5) u v a y r h (ka+5)
   (upper_res ka 12 1 (S h)) ltac:(clear - K ka;lia) (proj1 V) L (eq_ind_r (highBand ka) B E)
   H (choose_high ka K)) as (rho & b & Paid & Step).
 rewrite E in Paid.
 exists f,W,s,x,u,v. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact Y|]. split;[exact D|]. split;[exact B|]. exists rho,b. split;[exact Paid|].
 eapply progress_trans;[exact Path|exact Step].
Qed.
Theorem regular_high n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 joined28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (first_high n _ _ _ _ K (regular_rise n gd R e K D G)).
Qed.
End lin3e498_join.

Module lin3e499_train.
Import lin3r_rules lin3e35_kap lin3c3_marker lin3e209_supply lin3e216_room lin3e359_return lin3e359_end lin3e92_inv lin3e480_early lin3e360_open
 lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e222_guard lin3e20_zone lin3e222_child lin3e223_place lin3e203_ret
 lin3e473_tower lin3e370_initial lin3e224_class lin3e494_front lin3e223_cycle lin3e223_return lin3e224_rear lin3e498_band lin3e224_cross
 lin3e366_train lin3e233_train lin3e225_gap lin3e225_short lin3e225_contact lin3e493_land lin3e371_end lin3e371_tower lin3e227_above lin3e498_join
 lin3e499_contact lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma saved_train ka W s x f d :
 6<=ka -> towerBudget ka d ->
 (d-power (next_size (P0K ka))-power (depthD ka)<=Z.of_nat f)%Z ->
 (Z.of_nat W<=120*p4 (depthD ka))%Z -> carryData ka 12 1 s x ->
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (p4 (depthD ka)<=3*Z.of_nat y)%Z -> smallTrain ka (depthD ka) y f.
Proof.
 intros H Budget Far Cap C y L. assert (K:3<=ka) by lia.
 pose proof (shrink_upper ka s (cycleRear ka 12 1 W) K (proj1 C)) as B.
 destruct (early_data ka 14 4 H ltac:(lia) ltac:(lia)) as (_ & [A _] & _).
 pose proof (shrink_merge ka 14 4 W K ltac:(lia)) as M.
 change (cycleRear ka 12 1 W<=W) in M. fold y in B.
 pose proof (wideD ka) as (Z0 & _). unfold smallTrain. split.
 - unfold upperP,Pnx,PK in Z0. lia.
 - split;[unfold qHigh,depthD,sizeD,z3,above,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia|].
   split;[exact L|]. split;[clear - B M Cap;lia|]. unfold towerBudget in Budget. clear - Budget Far. lia.
Qed.
Definition returned28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in let e:=throughD ka z in
 let b:=balanced ka (remT ka 12 3) in
 exists f W s x u v j h,
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 smallTrain ka z y f /\ highBand ka b /\
 (p4 (S e)<=Z.of_nat j /\ Z.of_nat f-power e<=Z.of_nat h /\
 Z.of_nat j=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) /\
 Z.of_nat h=Z.of_nat f-debtR e (endValue (qHigh ka) z (upperDebt ka b y)))%Z /\
 src -[tm]->+ underToken (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) j (trainE e h R).
Theorem high_return n Fb R d src : 6<=level n -> towerBudget (level n) d ->
 joined28 n Fb R d src -> returned28 n Fb R d src.
Proof.
 intros K Budget (f & W & s & x & u & v & Far & C & V & Y & _ & B & rho & a & Paid & Path).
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
 exists f,W,s,x. exists u,v,j,h. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact S0'|]. split;[exact B|]. split;[exact (conj A (conj T (conj Eq F)))|].
 eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Contact|exact Last].
Qed.
Theorem regular_return28 n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 returned28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (high_return n _ _ _ _ K (proj2 (enough_depth ka e D)) (regular_high n gd R e K D G)).
Qed.
End lin3e499_train.
