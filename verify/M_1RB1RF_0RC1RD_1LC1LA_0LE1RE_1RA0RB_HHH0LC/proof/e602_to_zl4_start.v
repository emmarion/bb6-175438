(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand e112_to_e216_room e12_to_e12_place
 e136_to_e608_balance e137_to_e293_walk e197_to_e356_size e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift
 e270_to_e615_leaf e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra
 e407_to_e490_ten e488_to_e607_rise e494_to_h10_route e497_to_i26_chain e52_to_e52_e2 e53_to_e231_rear
 e540_to_e559_prefix e74_to_e96_ind e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e602_seed.
Import lin3e221_loop lin3e227_start lin3e540_entry lin3e602_drive.
Definition measuredSeed {ic:lin3e476_step.Far} n bare u f j c :=
 let k:=level n in lin3e506_start.reserve k j /\
 measured n bare u f 0 true (firstHeight k) (zStart k j) c.
End lin3e602_seed.

Module lin3e607_stack.
(* The first ascent needs the saved gap and a bound on the mass. *)
Import List lin3e203_ret lin3e359_end lin3e360_open lin3e365_bound lin3e365_merge lin3e485_clock
 lin3e494_front lin3e492_up lin3e220_choice lin3e490_ten lin3e134_tok lin3e209_supply lin3e216_room lin3e366_drop
 lin3e366_join lin3e370_limit lin3e480_prices lin3e490_post lin3e491_mass lin3e407_stack lin3e407_ledger lin3e366_train lin3e16_child lin3e35_kap lin3e36_res
 lin3e78_old lin3e16_turn lin3e213_train lin3r13_psi lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values lin3e213_pair lin3e233_word
 lin3e246_phase lin3e365_middle lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e190_merge lin3e93_sweep lin3e107_cfold
 lin3e205_pair lin3e359_cross lin3e359_size lin3e365_budget lin3e359_return lin3e356_width
 lin3e365_start lin3e208_gaps lin3e197_bounds lin3e197_span lin3e204_marker lin3e136_gap lin3e96_ind
 lin3d25_train lin3e12_place lin3d27_death lin3e359_walk lin3e197_dash lin3e82_word lin3c3_marker lin3e105_skel lin3e204_end.
Definition tag_odd m R d lim src :=
 let ka:=S m+2 in let q:=next_size (P0K ka) in let l:=from_index m 12 in
 exists h s n G dst, tagged lim (d-power q) h /\
 (Z.of_nat (mass (FO (above ka) t1) s (N.to_nat n) (N.to_nat G))<=12*p4 (above ka))%Z /\
 src -[tm]->+ dst /\
 stoppedOdd (above ka) (suffix12 m R h) dst (ls l (btoks (stripe ka 10 1))) s n G.
Theorem preserve_odd m R d lim src : 1<=m -> 4<=i0K (S m+2) ->
 (power (next_size (P0K (S m+2)))<=d)%Z ->
 regular_window_tag m R d lim src -> tag_odd m R d lim src.
Proof.
 intros M I4 Pow Start.
 destruct Start as (c & x & y & u & g & C & D & Y & U & ((Far & Max) & Tag) & Run).
 set (ka:=S m+2) in *.
 assert (H:3<=ka) by (unfold ka;lia). assert (K:4<=ka) by (unfold ka;lia).
 set (p:=P0K ka) in *.
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 destruct (regular_marker ka 0 c x y u H ltac:(lia) C D Y U) as (Sup & A & Marker).
 pose proof (initial_budget p u (pair_width ka 2) _ P (proj2 U) (early_width ka 2 H ltac:(lia)) Sup) as T.
 set (Jinput:=inputV ka 0 x y u) in *.
 pose proof (returned_bound p _ P A) as Fbound.
 set (l:=residual m false (Lres m)) in *.
 destruct (Marker l (trainR (dtr (wide p-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> R)))
  as (W & G & j & RepW & Cost & Turn).
 destruct (regular_return p Jinput W G g P A RepW (Z.le_trans _ _ _ Pow Far)) as (Paid & NextRet).
 destruct (NextRet l j R) as (v & Price & Lo & Back).
 assert (V:(Z.of_nat v=Z.of_nat (u+pair_width ka 2+first_cost p (beyondDb ka 0 x y)+fee p)
    +returnV p Jinput+p4 (S (next_size p))-4*Z.of_nat (next_size p)-6)%Z).
 { fold p in Cost. clear - Price Cost. lia. }
 assert (Hi:(Z.of_nat v<=3*p4 (S (next_size p)))%Z) by (clear - V T Fbound;lia).
 assert (TaggedV:tagged lim (d-power (next_size p)) (remains (next_size p) (returnV p Jinput) g)).
 { apply debit_tag;[exact (conj (conj Far Max) Tag)|exact Paid|exact Pow|apply return_mod]. }
 assert (RunStart:src -[tm]->+ start4_at m R v (remains (next_size p) (returnV p Jinput) g)).
 { eapply progress_trans;[exact Run|]. unfold dead,ka. rewrite (lin3e205_pair.next m false).
   exact (progress_evstep_trans _ _ _ _ Turn Back). }

 destruct (saved_merge m R v (remains (next_size p) (returnV p Jinput) g) K Lo)
   as (b1 & _ & _ & (W1 & Eq1) & (Fund & Room) & rho1 & n1 & Paid1 & Step1).
 fold ka in Lo,Hi,TaggedV,W1,Eq1,Fund,Room,Paid1,Step1.
 set (t:=residueM ka 6 2 b1) in *.
 destruct (tested_ascent ka 4 1 (reserve10 ka) rho1 n1 t (from_index m 12) (stripe ka 10 1)
   (suffix12 m R (remains (next_size p) (returnV p Jinput) g)) K
   ltac:(clear;lia) ltac:(clear - K;lia) ltac:(clear - K;lia) W1 Paid1 Eq1 Fund)
   as ((Pos & Yfalls & Limit) & s1 & z1 & Num & Up).
 pose proof (available ka v H Hi) as Uavail.
 assert (Amount:(Z.of_N (N.of_nat (afterChild ka t))<=p4 (sizeM ka)*p4 (sizeM ka))%Z)
   by (rewrite nat_N_Z;exact (Z.le_trans _ _ _ Room Uavail)).
 exists (remains (next_size p) (returnV p Jinput) g),s1,z1,(N.of_nat (afterChild ka t)).
 eexists. split;[exact TaggedV|]. split.
 - pose proof (proj2 (linear_price ka 10 3 K ltac:(clear;lia) ltac:(clear - K;lia) ltac:(unfold expZ;clear;lia))) as A0.
   refine (ascent_band ka 10 (reserve10 ka) s1 z1 _ H A0 (Z.lt_le_incl _ _ Pos) Num _).
   eapply Z.le_trans;[exact Amount|]. rewrite <-lin3e214_end.p4plus.
   apply compare_p4. unfold sizeM,PEof,above,childWidth. lia.
 - split.
   + eapply progress_trans;[exact RunStart|]. exact (progress_trans _ _ _ _ Step1 Up).
   + pose proof (child_middle ka 10 3 (reserve10 ka) s1 z1 (N.of_nat (afterChild ka t)) H Num Yfalls Limit Amount) as Mid.
     split;[exact Mid|].
     pose proof (odd_register (above ka) s1 (N.of_nat (afterChild ka t)) (ls (from_index m 12) (btoks (stripe ka 10 1)))
       (N.to_nat z1) (suffix12 m R (remains (next_size p) (returnV p Jinput) g)) ltac:(unfold above,childWidth;lia) (proj1 Num) Mid) as At.
     rewrite Nat2N.id in At |- *. exact At.
Qed.
End lin3e607_stack.

Module lin3e607_seed.
Import lin3r_rules lin3e216_room lin3e221_loop lin3e359_return lin3e366_join lin3e36_res lin3e371_drain lin3e371_row lin3e476_step lin3e491_instances
 lin3e500_price lin3e540_entry lin3e91_chain lin3e607_rise lin3e602_seed lin3e607_stack lin3e93_sweep
 lin3e203_ret lin3e359_end lin3e360_open lin3e365_bound lin3e365_merge lin3e485_clock
 lin3e494_front lin3e492_up lin3e220_choice lin3e490_ten lin3e134_tok lin3e209_supply lin3e366_drop
 lin3e366_join lin3e370_limit lin3e480_prices lin3e490_post lin3e491_mass lin3e407_stack lin3e407_ledger lin3e366_train lin3e16_child
 lin3e35_kap lin3e78_old lin3e16_turn lin3e213_train lin3r13_psi lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values
 lin3e213_pair lin3e233_word lin3e246_phase lin3e365_middle lin3r_round lin3t_round lin3b1_jump lin3e190_merge lin3e107_cfold
 lin3e491_fund lin3c3_marker lin3e137_cnt lin3e223_place lin3e223_token lin3e367_join lin3e370_initial lin3e486_front lin3e223_cycle
 lin3e223_return lin3e224_rear lin3e224_class lin3e92_inv lin3e224_cross lin3e224_merge lin3e498_band lin3e221_cross lin3e227_place lin3e602_drive
 lin3e499_train lin3e225_contact lin3e225_short lin3e227_above lin3e371_end lin3e371_tower lin3e499_contact lin3e240_guard.
Section Far. Context {ic:lin3e476_step.Far}.
Definition within (lim:Z*Z) f :=
 (Z.of_nat f<=fst lim /\ Z.of_nat f mod 4=snd lim)%Z.
Theorem saved_seed n src bare q lim : let ka:=level n in let d:=(3*p4 (reserve_at bare q))%Z in
 4<=ka -> (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z -> towerBudget ka d ->
 tag_odd (S n) (right_at bare q) d lim src ->
 exists h j c,within lim h /\ src -[tm]->+ c /\ measuredSeed n bare q h j c.
Proof.
 intros ka d K Budget Tower Start. set (R:=right_at bare q) in *.
 destruct Start as (h & s & cn & G & dst0 & ((Far & BoundH) & Tag) & Bound & Run & M & W & N & j & Q & Cost & At).
 fold ka in Bound.
 rewrite At,(shapeD (S n) R h) in Run.
 destruct (train_return (above ka) (spanD ka) _ W N h (scalesD ka) M Q
   ltac:(clear - Budget Far;unfold depthD in Budget;unfold ka,level in *;lia)) as (((L & U) & E) & Step).
 destruct (Step (ls (from_index (S n) 12) (btoks (stripe ka 10 1))) j R)
   as (y & (Y & Exact) & Move).
 pose proof (return_limit _ _ _ _ (scalesD ka) M Bound) as Max.
 cbn [clS firstOdd] in Cost. rewrite Cost in Exact.
 match type of E with Z.of_nat ?f0 = _ => set (f:=f0) in * end.
 assert (Yhi:(Z.of_nat y<=120*p4 (depthD ka))%Z).
 { clear - Max Exact. unfold depthD. unfold ka in *. rewrite Exact. exact Max. }
 assert (TagF:tagged lim (d-power (next_size (P0K ka))-power (depthD ka)) f).
 { unfold depthD. fold ka. match type of E with _=(_-lin3e203_ret.exitCost ?z0 (valueD ?p0 ?I0))%Z =>
     pose proof (bill_mod z0 p0 I0) as Zero end.
   unfold tagged. clear - E Far U BoundH L Tag Zero. unfold ka,level in *. lia. }
 assert (RunSaved:src -[tm]->+ post_saved (S n) R y f)
   by exact (progress_evstep_trans _ _ _ _ Run Move).
 set (z:=depthD ka) in *. destruct TagF as ((FarF & MaxF) & ModF).
 pose proof (paid_range ka y _ K (proj1 (wideD ka)) (conj Y Yhi)) as Amount.
 pose proof (return_room ka y Y) as Ur.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
 change (4096<=p4 (upperP ka))%Z in O.
 set (W0:=lowerGap ka 12 1 (N.of_nat y)).
 assert (RunPlaced:src -[tm]->+ placed ka 12 2 (from_index (S n) 14) W0 (mk6 *> end_train z f R)).
 { set (l:=from_index (S n) 14).
   set (r:=end_train z f R).
   assert (J:from_index (S n) 12=two_in ka 10 l).
   { apply (from_pair (S n) 10). pose proof (kL_ge (S n)). unfold cntA. destruct (Nat.even (S n));lia. }
   unfold post_saved in RunSaved. rewrite J,lin3d27_death.CHr_ls in RunSaved.
   destruct (place_under ka 10 1 (N.of_nat y) l (mk6 *> r) [2;y] [lin3r_round.Tp] r
     K (proj1 (early_merge ka 12 1 K ltac:(lia) ltac:(lia))) Ur ltac:(repeat constructor;lia) eq_refl
     ltac:(pose proof (push_gap [] (N.of_nat y) [lin3r_round.Tp] r) as Ygap;rewrite Nat2N.id in Ygap;exact Ygap))
     as (_ & Place).
   exact (progress_trans _ _ _ _ RunSaved Place). }
 clear RunSaved Ur O.
 set (r:=mk6 *> end_train z f R) in *.
 set (l:=from_index (S n) 28).
 assert (Jrelay:from_index (S n) 14=lin3i26_chain.relayStack ka 12 l).
 { unfold ka,level,l,from_index.
   replace (cntA (S n) false-14) with (14+(cntA (S n) false-28))
     by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
   reflexivity. }
 rewrite Jrelay in RunPlaced.
 destruct (lin3i26_chain.open_chain ka 0 W0 l r z ltac:(lia) K (proj1 (wideD ka)) Amount)
   as (s1 & x1 & u1 & v1 & rho & a & C & V & Yopen & Band & Paid & MoveOpen).
 pose proof (progress_trans _ _ _ _ RunPlaced MoveOpen) as PathHigh.

 set (y1:=upperRemainder ka s1 (cycleRear ka 12 1 W0)) in *.
 set (xs:=stripe ka 26 5) in *. set (b1:=balanced ka (remT ka 12 3)) in *.
 pose proof (saved_train ka y1 f d Tower FarF Yopen) as Small.
 fold z in Small. pose proof Small as (Z0 & (Lscale & Hscale) & Low & CapY & Fund).
 assert (J:4100<=y1).
 { pose proof (compare_p4 8 z ltac:(lia)) as Qcmp. change (65536<=p4 z)%Z in Qcmp. clear - Low Qcmp. lia. }
 destruct (contact_band ka z b1 y1 rho a l xs (bigToken u1 v1) (mk6 *> end_train z f R)
    ltac:(clear - K ka;lia) Lscale Band Paid ltac:(clear - J y1;lia) CapY) as (Debt & Ready).
 destruct (train_stop (qHigh ka) z _ _ (highLeft l xs (bigToken u1 v1)) f R Z0
   ltac:(lia) Debt Ready Fund) as (j0 & h0 & (Jbound & Eq & (CostJ & D0) & F) & Last).
 assert (WithinH:within lim h0).
 { unfold within in *. pose proof (fresh_mod (qHigh ka) z (upperDebt ka b1 y1)) as Mod.
   clear - D0 F MaxF ModF Mod. lia. }
  set (E0:=throughD ka z).
 assert (Path:src -[tm]->+ underToken l xs (bigToken u1 v1) j0 (trainE E0 h0 R)).
 { exact (progress_evstep_trans _ _ _ _ PathHigh Last). }
 change (p4 (S E0)<=Z.of_nat j0)%Z in Jbound.

 assert (J3:3<=j0).
 { pose proof (compare_p4 1 (S E0) ltac:(lia)) as Qcmp. change (4<=p4 (S E0))%Z in Qcmp. clear - Jbound Qcmp. lia. }
 destruct (store_train E0 h0 R j0 (right_finite bare q)) as (Rt & Stored & Rear).
 destruct (first_stripe false n j0 (trainE E0 h0 R) Rt u1 v1 K V J3 (Rear ka))
   as (dst & Qfinal & Next).
 exists h0,j0,dst. split;[exact WithinH|]. split;[exact (progress_trans _ _ _ _ Path Qfinal)|].
 split.
 - split;[exact Jbound|]. rewrite Eq. exact (train_price _ _ _ _ _ K Small Band).
 - split.
   + apply first_credit. eapply Z.le_trans;[|exact CostJ]. apply Z.sub_le_mono_r. exact FarF.
   + exists Rt. exact (conj Stored Next).
Qed.
(* From the first sweep to the clock at every regular opening. *)
Theorem window_seed n src bare q lim : let ka:=level n in let d:=(3*p4 (reserve_at bare q))%Z in
 4<=ka -> (lin3e203_ret.power (lin3e359_end.next_size (lin3e35_kap.P0K ka))+2*lin3e203_ret.power (depthD ka)<=d)%Z -> lin3e371_tower.towerBudget ka d ->
 lin3e407_stack.regular_window_tag (S n) (right_at bare q) d lim src ->
 exists h j c,within lim h /\ src -[tm]->+ c /\ measuredSeed n bare q h j c.
Proof.
 intros ka d K B T P. assert (M:1<=S n) by lia. assert (E:ka=S (S n)+2) by (unfold ka,level;lia). rewrite E in B.
 assert (Pw:(lin3e203_ret.power (lin3e359_end.next_size (lin3e35_kap.P0K (S (S n)+2)))<=d)%Z).
 { assert (Z0:(0<=lin3e203_ret.power (depthD (S (S n)+2)))%Z) by (unfold lin3e203_ret.power;apply Z.pow_nonneg;lia). clear - B Z0. lia. }
 pose proof (lin3e607_stack.preserve_odd (S n) _ _ _ _ M
   ltac:(unfold ka,level in K;unfold lin3e36_res.i0K;pose proof (Nat.div_mod (S (S n)+2) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S (S n)+2) 2 ltac:(lia));lia) Pw P) as O.
 exact (saved_seed n src bare q lim K B T O).
Qed.
End Far.
End lin3e607_seed.

Module lin3zl4_start.
(* Level 4 starts from the first swept tape. *)
Section S4_s4a.
Import Individual62 ES_v3 lin3r_rules lin3e35_kap lin3e52_e2 lin3e213_train lin3e96_ind lin3e91_chain lin3e197_guard lin3e206_toll lin3e358_entry
 lin3e407_stack lin3e607_parent lin3e93_sweep List Arith NArith ZArith Bool Lia.
Local Open Scope Z_scope.
Definition a2 : N := (4+3*e2_s+e2_n)%N.
Definition d2 : Z := 3*p4 63068.
Lemma form2_l4 : swForm (SwO (N.to_nat 63084) e2_s e2_n).
Proof. cbn [swForm]. split;[lia|]. split;apply N.leb_le;vm_compute;reflexivity. Qed.
Lemma rich : credit 0+d2<=Z.of_N a2.
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma d2nn : 0<=d2. Proof. unfold d2. pose proof (four_pos 63068). lia. Qed.
End S4_s4a.
Section S4_s6.
Import Individual62 ES_v3 lin3r_rules lin3e35_kap lin3e52_e2 lin3e213_train lin3e96_ind lin3e91_chain lin3e197_guard lin3e206_toll lin3e358_entry
 lin3e407_stack lin3e607_parent lin3e93_sweep List Arith NArith ZArith Bool Lia.
Local Open Scope Z_scope.
Lemma nn68 : N.to_nat 63068=63068%nat. Proof. vm_cast_no_check (eq_refl (N.to_nat 63068)). Qed.
Lemma res4 : lin3e476_step.reserve_at false (N.to_nat 63084)=N.to_nat 63068.
Proof. unfold lin3e476_step.reserve_at. cbv iota. lia. Qed.
Lemma d2eq : d2=3*p4 (lin3e476_step.reserve_at false (N.to_nat 63084)).
Proof. rewrite res4,nn68. reflexivity. Qed.
Lemma budgetA : (lin3e203_ret.power (lin3e359_end.next_size (P0K 4))+2*lin3e203_ret.power (lin3e366_join.depthD 4)<=d2)%Z.
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma budgetB : lin3e371_tower.towerBudget 4 d2.
Proof. unfold lin3e371_tower.towerBudget. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Opaque N.to_nat.
End S4_s6.
Section C4_s1.
Import Individual62 ES_v3 lin3r_rules lin3e52_e2 lin3e96_ind lin3e91_chain lin3e197_guard lin3e206_toll lin3e358_entry lin3e607_parent List Arith NArith
 ZArith Bool Lia lin3e35_kap lin3e36_res lin3e78_old lin3e356_width lin3e21_res lin3e35_cst lin3e19_can lin3c7_cross lin3e407_stack
 lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Notation tm := lin3r_rules.tm.
Theorem start4c : exists gd h j c, Z.of_nat gd=minGap 0+(Z.of_N (4+3*e2_s+e2_n)%N-thrD 0) /\
  lin3e607_seed.within (Z.of_nat gd,Z.of_nat gd mod 4) h /\
  swCfg 0 (SwO (N.to_nat 63084) e2_s e2_n) -[tm]->+ c /\
  lin3e602_seed.measuredSeed 0 false (N.to_nat 63084) h j c.
Proof.
 destruct (enter_regular 0 (N.to_nat 63084) e2_s e2_n d2 d2nn form2_l4 rich) as (gd & Run & G & Room).
 pose proof (lin3e607_parent.initial_parent 1 gd (farS (FarO (N.to_nat 63084))) d2 (Z.of_nat gd,Z.of_nat gd mod 4) _ d2nn Room (conj (Z.le_refl _) eq_refl) eq_refl) as P.
 set (d3:=3*p4 (lin3e476_step.reserve_at false (N.to_nat 63084))). pose proof (d2eq:d2=d3) as D3.
 pose proof (eq_ind _ (fun z=>lin3e203_ret.power (lin3e359_end.next_size (P0K 4))+2*lin3e203_ret.power (lin3e366_join.depthD 4)<=z) budgetA _ D3) as A.
 pose proof (eq_ind _ (fun z=>lin3e371_tower.towerBudget 4 z) budgetB _ D3) as B. match type of P with lin3e407_stack.regular_window_tag ?m ?R _ ?l ?x => pose proof (eq_ind _ (fun z=>lin3e407_stack.regular_window_tag m R z l x) P _ D3) as P1 end.
 destruct (lin3e607_seed.window_seed 0 _ false (N.to_nat 63084) _ (le_n 4) A B P1) as (h & j & c & L & R & Ms).
 exists gd,h,j,c. split;[exact G|]. split;[exact L|]. split;[exact (progress_trans _ _ _ _ Run R)|exact Ms].
Qed.
End C4_s1.
End lin3zl4_start.
