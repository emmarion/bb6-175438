(* 24 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk
 e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact
 e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e33_to_e509_amount e360_to_e496_extra e361_to_h04_return e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e488_to_e607_rise e494_to_h10_route e495_to_e498_short e508_to_e510_size
 e53_to_e231_rear e540_to_e559_prefix e595_to_e595_range e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
From L3 Require lin3e514_link.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h17_e528_scale.
Import lin3h15_base lin3h15_e525_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e9_inv.btoks lin3e222_child.afterChild
 lin3e230_cost.thirdGap lin3e203_ret.power lin3e257_exit.exitR lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Lemma append_calls ka p q Q v z w t a b :
 calls ka Q p v z w t -> calls ka (Q+p) q w t a b ->
 calls ka Q (p+q) v z a b.
Proof.
 revert Q v z. induction p as [|p IH];intros Q v z.
 - intros [-> ->]. rewrite Nat.add_0_r. auto.
 - intros (x & A & L) T. exists x. split;[exact A|].
   apply IH;[exact L|]. replace (S Q+p) with (Q+S p) by lia. exact T.
Qed.
End Line.
End lin3h17_e528_scale.

Module lin3x03_u_e595_bills.
Import lin3e41_tow lin3e257_div lin3e525_tick lin3e259_index lin3e38_fin lin3e223_place lin3e34_tr lin3e20_zone lin3e505_clock lin3e255_tick lin3e41_cyc
 lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_clock lin3h15_e525_depth
 lin3h15_e525_root lin3h15_e525_plan lin3h17_e546_gate lin3h17_e546_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid token exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma solid_less ka Q m j : j<=m -> lin3e544_head.solid (upperP ka) (writes ka Q m) ->
 lin3e544_head.solid (upperP ka) (writes ka Q j).
Proof.
 unfold lin3e544_head.solid,writes. rewrite !Forall_map,!Forall_forall. intros J H x I.
 apply H. apply in_seq. apply in_seq in I. lia.
Qed.
Lemma next_solid ka Q m G a b :
 5<=ka -> rootLimit ka Q -> ordinary Q (m,G,a,b) ->
 lin3e544_head.solid (upperP ka) (writes ka (S Q) (S m)).
Proof.
 intros K H O. pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ (PeanoNat.Nat.lt_le_incl 4 _ K))) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ (PeanoNat.Nat.lt_le_incl 4 _ K) H O) as [L _].
 assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
 pose proof (proj2 (lin3e544_head.budget_solid (root ka 0 0 0) (due ka Q) (writes ka Q m)
   (conj (lin3e255_tick.root_ok ka 0 0 0 ltac:(lia)) (conj U L)))) as S1.
 change (dP (root ka 0 0 0)) with (upperP ka) in S1. rewrite rewrite_row in S1 by (assumption||lia). exact S1.
Qed.
Theorem split_tick ka Q m G g gf (z':list lev) :
 4<=ka -> ordinary Q (m,G,Some g,Some gf) -> fundsAt ka Q (m,G,Some g,Some gf) ->
 (exists i j k, lin3e257_gate.enough (root ka i j k) (exitPay ka Q m) g gf) ->
 fundsAt ka (S Q) (advance ka Q (m,G,Some g,Some gf)) /\
 lvOf (upperP ka) (afterCarry (upperP ka) (due ka Q) (writes ka Q m) g)::z'=line ka (S Q) (advance ka Q (m,G,Some g,Some gf)) z'.
Proof.
 intros K O B (i & j & k & Pay).
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B);subst G.
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 unfold afterCarry. rewrite Y. unfold rs. unfold line. rewrite drop_row by (assumption||lia). reflexivity.
Qed.
Theorem priced_tick ka Q v z z' :
 4<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 call ka Q v z z' ->
 fundsAt ka (S Q) (advance ka Q v) /\
 Rise (upperP ka) (due ka Q) (line ka Q v z) (line ka (S Q) (advance ka Q v) z').
Proof.
 intros K H O B C.
 pose proof (old_enough Q _ O) as M.
 destruct v as [[[m G] a] b]. change (m<=Q) in M.
   apply (proj1 (limit_iff _ _ K)) in H.
   pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
   destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
   assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
   pose proof (lvg2_K ka ltac:(lia)) as D. fold (upperP ka) in D.
   assert (W:forall i j k,budgeted (root ka i j k) (due ka Q) (writes ka Q m)).
   { assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U L)). }
   set (rs:=writes ka Q m) in *.
   destruct a as [g|].
   + assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m)
       by exact (last_out _ _ _ K M).
     destruct b as [gf|].
     * destruct C as ((i & j & k & Pay) & A).
       destruct (split_tick ka Q m G g gf z' K O B ltac:(exists i,j,k;exact Pay)) as [Funds Row].
       split;[exact Funds|]. rewrite <-Row. destruct B as (E & B);subst G.
       rewrite <-Y in F,Pay,A.
       pose proof (RiseCarry (root ka i j k) (due ka Q) rs g gf z z' (W i j k)
           (conj eq_refl B) F Pay A) as R.
       exact R.
     * change (z'=z) in C. subst z'. destruct B as (E & B);subst G. split.
       { pose proof (lin3e525_raw.var_merge lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ D P4 0%Z _ _ g z (conj eq_refl B) L) as T.
         cbv zeta in T. unfold rs in T. fold (upperP ka) in T. rewrite (last_out ka Q m K M),drop_row in T by assumption. exact (proj2 (T F)). }
       rewrite <-Y in F.
       pose proof (RiseMerge (root ka 0 0 0) (due ka Q) rs g z (W 0 0 0) (conj eq_refl B) F) as R.
       change (dP (root ka 0 0 0)) with (upperP ka) in R.
       unfold mgS,rs in R. rewrite last_out,drop_row in R by assumption. exact R.
   + change (z'=z) in C. subst z'.
     split.
     { pose proof (lin3e525_raw.var_place lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ D P4 0%Z _ _ G b z B L) as T.
       cbv zeta in T. unfold rs in T. fold (upperP ka) in T. rewrite (last_out ka Q m K M),rewrite_row in T by assumption. exact (proj2 T). }
     pose proof (RisePlace (root ka 0 0 0) (due ka Q) rs G b z (W 0 0 0) B) as R.
     change (dP (root ka 0 0 0)) with (upperP ka) in R.
     unfold plS,rs in R. rewrite last_out,rewrite_row in R by assumption. exact R.
Qed.
Theorem priced_before ka Q q v z w z' :
 4<=ka -> (forall i, i<Q+q -> rootLimit ka i) -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K. revert Q v z. induction q as [|q IH];intros Q v z H O B C.
 - destruct C as [-> ->]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - destruct C as (t & A & U).
   destruct (priced_tick ka Q v z t K (H Q ltac:(lia)) O B A) as [F Step].
   rewrite amount_at in Step.
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) _ t H (next_ordinary ka Q v O) F U) as [L Y].
   split;[exists (line ka (S Q) (advance ka Q v) t);exact (conj Step L)|exact Y].
Qed.
Theorem priced_bills ka Q q v z w z' :
 4<=ka -> rootLimit ka (Q+q) -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K H. exact (priced_before ka Q q v z w z' K (fun i L=>prior_limit ka i (Q+q) K (Nat.lt_le_incl _ _ L) H)).
Qed.
End Line.
End lin3x03_u_e595_bills.

Module lin3e578_move.
Import lin3r_rules lin3e223_place lin3e227_relay lin3e221_loop lin3e525_bridge lin3e525_relay lin3e577_tick.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt.
Notation roomAt := lin3e525_relay.roomAt.
Theorem free_up n Fb R Q z z' c :
 let ka:=level n in roomAt n Q ->
 freeAt n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka M H T. exact (free_stepO false n Fb R Q z z' c M H T).
Qed.
End lin3e578_move.

Module lin3e583_start.
Import lin3e582_flow lin3e583_pass.
Local Open Scope nat_scope.
Lemma route_steps P f Q q a p z b e w :
 routeActions P f Q q a p z b e w -> p<=e.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z A.
 - destruct A as (_ & -> & _). lia.
 - destruct A as (g & h & t & V & T). exact (Nat.le_trans _ _ _
     (route_order _ _ _ _ _ _ _ _ V) (IH _ _ _ _ T)).
Qed.
End lin3e583_start.

Module lin3e614_free.
Import Individual62 lin3e20_zone lin3e583_start lin3r_rules lin3e221_loop lin3e223_place lin3e371_end lin3e521_scale lin3e525_bridge lin3e525_relay
 lin3e540_touch lin3e540_visit lin3e577_tick lin3e578_move lin3e582_flow lin3e583_pass.
Local Open Scope nat_scope.
Lemma flat_action P r a p z b i w :
 routeAt P r a p z b i w -> i=p -> goesUp P r z w.
Proof.
 intro V.
 destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|ds ss C x v p Scan Space].
 - intros _. exact A.
 - pose proof (short_grows j p). unfold e in *. lia.
 - unfold dbHeight,endHeight in *. lia.
Qed.
Local Opaque freeAt upperP.
Lemma free_single n Fb R Q z t c :
 lin3e525_relay.roomAt n Q -> freeAt n Fb R Q z c ->
 goesUp (upperP (level n)) (atDate (level n) Q) z t ->
 exists s,c -[tm]->+ s /\ freeAt n Fb R (S Q) t s.
Proof.
 unfold atDate. exact (lin3e578_move.free_up n Fb R Q z t c).
Qed.
(* In a path with the same height at both ends, every intermediate height
   is equal to it. It suffices to execute an ascent at each earlier date. *)
Lemma flat_steps P g m (A:nat -> list lev -> state * (side * sym * Stream sym) -> Prop) :
 (forall j t c v, S j<=m -> A j t c -> goesUp P (g j) t v ->
    exists dst,c -[tm]->+ dst /\ A (S j) v dst) ->
 forall j q a p t b w c, j+q<=m -> 0<q ->
 routeActions P g j q a p t b p w -> A j t c ->
 exists dst,c -[tm]->+ dst /\ A (j+q) w dst.
Proof.
 intros Walk j q. revert j. induction q as [|q IH];intros j a p t b w c L H T B;[lia|].
 destruct T as (d & i & v & U & Y).
 assert (i=p) by (pose proof (route_steps _ _ _ _ _ _ _ _ _ _ Y);
    pose proof (route_order _ _ _ _ _ _ _ _ U);lia). subst i.
 destruct (Walk j t c v ltac:(lia) B (flat_action _ _ _ _ _ _ _ _ U eq_refl))
    as (s & Run & Next).
 replace (j+S q) with (S j+q) in L |- * by lia.
 destruct q as [|q].
 - destruct Y as (_ & _ & <-). rewrite Nat.add_0_r. exists s. exact (conj Run Next).
 - destruct (IH (S j) d p v b w s L ltac:(lia) Y Next) as (dst & R & End).
   exists dst. exact (conj (progress_trans _ _ _ _ Run R) End).
Qed.
End lin3e614_free.

Module lin3h17_base.
Import lin3e223_place lin3e230_fire lin3e93_sweep.
Local Open Scope Z_scope.
Definition loadedW ka v :=
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
End lin3h17_base.

Module lin3h17_e595_birth.
Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3e288_class lin3e255_tick lin3e38_fin lin3e223_place lin3e299_loose lin3e20_zone lin3e512_turn
 lin3e508_dist lin3e230_fire lin3e391_range lin3e297_interval lin3e38_sz lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h15_e525_plan lin3h16_e507_seq
 lin3h16_e512_range lin3h16_e512_turn lin3h16_e513_gap lin3h17_base lin3h17_e546_gate lin3h17_e512_turn lin3h17_e513_gap lin3h17_e514_place lin3h17_e515_fund
 lin3h17_e557_band lin3h17_top.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation top_four := (@lin3h17_top.top_four LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Opaque upperP.
Lemma priced_gaps ka d v :
 (4<=ka)%nat -> rootLimit ka (2*d+3) -> loadedW ka v ->
 120*p4 (third ka)<=rest ka d v.
Proof.
 intros K H (A & B).
 pose proof (at_four ka d K H) as R.
 destruct (proj1 (regular_lands ka d K R)) as [Y [W _]].
 pose proof (bill_interval (upperP ka) (payout ka d) (fee ka d)
    (regA_PL ka 1 ltac:(lia)) Y W) as I.
 change (0<=cost ka d<=8*p4 (third ka)) in I.
 destruct R as (C & _ & D & _).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 assert (X:Z.of_nat v<=2*saved ka d v).
 { unfold saved. rewrite lock_value.
   exact (lower_at (upperP ka) v (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)) (regA_PL ka 1 ltac:(lia)) B C ltac:(lia)). }
 unfold rest. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Lemma priced_birth k d v :
 4<=k -> rootLimit k (2*d+3) -> loadedW k v ->
 calls k (2*d) 4 (refreshed d v) [] (startRow (S (S d)) (refund k d)) [placed k d v].
Proof.
 intros K W V. apply top_four. rewrite last_shape. split.
 - assert (F:rich (upperP k) (N.of_nat (v-2))).
   { pose proof (proj2 V). unfold rich. lia. }
   destruct (regular_gate k d _ K (at_four k d K W) F) as (_ & h & Pay).
   exists h,h,3. rewrite far_save. exact Pay.
 - pose proof (priced_gaps k d v K W V) as B.
   pose proof (lin3e508_dist.quad_pos (third k)) as U.
   pose proof (proj2 (proj2 (regA_PL k 1 ltac:(lia)))) as P.
   change (RegSz (Pnx (upperP k))) in P.
   pose proof (lin3e299_loose.toll_room _ P) as T. fold (third k) in T.
   change (Rise (Pnx (upperP k)) (rest k d v) [] [placed k d v]).
   unfold placed,loose. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End Line.
End lin3h17_e595_birth.

Module lin3h17_e595_handoff.
Import lin3e42_fast lin3e288_class lin3e255_tick lin3e38_fin lin3e223_place lin3e34_tr lin3e227_room lin3e512_turn lin3h15_base lin3h15_e505_step
 lin3h17_base lin3h15_e525_depth lin3h15_e525_plan lin3h15_e505_clock lin3h16_e512_turn lin3h17_e512_turn lin3h17_e514_place lin3h17_e527_four
 lin3h17_e528_scale.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Section Line.
Context {LINE_ : Line}.
Lemma regular_bank k v :
 4<=k -> loadedW k v -> fundsAt k 4 (refreshed 2 v).
Proof.
 intros K L. pose proof (proj2 L) as B.
 change (B0of (upperP k) (M2K k)<=Z.of_N (N.of_nat (v-2)))%Z.
 apply large_B0.
 - exact (regA_PL k 1 ltac:(lia)).
 - exact (max_width _ (root_ok k 0 0 0 ltac:(lia))).
 - lia.
Qed.
(* The four calls that place the new row and the following three take either line from date 4 to 11. *)
Theorem seven_calls k v :
 4<=k -> @lin3h17_e546_gate.rootLimit LINE_ k 11 -> loadedW k v ->
 let t:=@lastRow LINE_ k 4 (@refund LINE_ k 2) in
 @bills LINE_ k 4 7 (@line LINE_ k 4 (refreshed 2 v) []) (@line LINE_ k 11 t [@placed LINE_ k 2 v]) /\ ordinary 11 t.
Proof.
 intros K H L t.
 pose proof (@lin3h17_e546_cut.prior_limit LINE_ k 7 11 K ltac:(lia) H) as H7.
 assert (C:@calls LINE_ k 4 7 (refreshed 2 v) [] t [@placed LINE_ k 2 v]).
 { exact (@append_calls LINE_ k 4 3 4 _ _ _ _ _ _
    (@lin3h17_e595_birth.priced_birth LINE_ k 2 v K H7 L)
    (@three_calls LINE_ k 4 (@refund LINE_ k 2) [@placed LINE_ k 2 v])). }
 destruct (@lin3x03_u_e595_bills.priced_bills LINE_ k 4 7 (refreshed 2 v) [] t _ K H (conj eq_refl eq_refl) (regular_bank k v K L) C) as (B & O & _).
 exact (conj B O).
Qed.
End Line.
End lin3h17_e595_handoff.

Module lin3e548_count.
Import lin3e221_loop lin3e525_relay lin3e546_gate lin3e92_crossz lin3e83_law lin3e547_unit lin3e547_bounds lin3e137_cnt lin3e224_margin lin3e221_next.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma psize k : 6<=k -> (3000+1000*Z.of_nat k<=pK k)%Z.
Proof.
 intro K. pose proof (uK_l k ltac:(lia)) as U. unfold uK in U. rewrite pK_l.
 assert (H:(12000+3000*Z.of_nat k<=23*4^Z.of_nat k)%Z).
 { clear U. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Lemma stack_size n :
 let k:=level n in
 (pK k-2*Z.of_nat k-8<=4*Z.of_nat (cntA (S n) false))%Z.
Proof.
 intro k. pose proof (kL_closed (S n)) as L.
 pose proof (uK_l k ltac:(unfold k,level;lia)) as U. unfold uK in U. rewrite pK_l.
 replace (Z.of_nat k) with (Z.succ (Z.of_nat (S n+2))) in U by (unfold k,level;lia).
 rewrite Z.pow_succ_r in U by lia.
 unfold cntA. destruct (Nat.even (S n));unfold k,level in *;lia.
Qed.
Lemma psize_low k : 4<=k -> (1951+2*Z.of_nat k<=pK k)%Z.
Proof.
 intro K. assert (X:k=4 \/ 5<=k) by lia. destruct X as [->|X].
 - replace (pK 4) with 1959%Z by (vm_compute;reflexivity). lia.
 - pose proof (uK_l k ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (B:(6*Z.of_nat k+6000<=23*4^Z.of_nat k)%Z).
   { clear Y. induction X as [|m X IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia.
Qed.
Lemma early_room n Q : Q<=47 -> roomAt n Q.
Proof.
 intro H. pose proof (stack_size n) as X. cbv zeta in X.
 pose proof (psize_low (level n) ltac:(unfold level;lia)) as P.
 unfold roomAt,margin,smallIndex. lia.
Qed.
Theorem ceiling_count n q :
 let k:=level n in 6<=k -> rootLimit k q ->
 8*(36+8*S q)<7*cntA (S n) false /\ roomAt n (S q).
Proof.
 intros k K L. pose proof (stack_size n) as X. fold k in X.
 pose proof (psize k K) as H.
 assert (D:(slow q+2*Z.of_nat k+162<pK k)%Z).
 { destruct (lt_dec 0 q).
   - apply Z.lt_nge. intro A. exact (late_date k q (lin3r_rules.le_4_6 _ K) l A L).
   - unfold slow. lia. }
 unfold slow in D. unfold roomAt,margin,smallIndex. fold k. lia.
Qed.
End lin3e548_count.

Module lin3e582_step.
Import lin3e526_join.
Local Open Scope nat_scope.
Definition path_stop := path_stopO false.
End lin3e582_step.

Module lin3e559_return.
Import lin3e41_tow lin3e544_align lin3e505_step lin3e540_touch lin3e281_clear lin3e551_read lin3e544_head lin3e540_start lin3e558_chain lin3e526_test
 lin3e512_turn lin3e559_bill.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Lemma single_visible d row r y :
 let z:=zoneT [d] (cleared [d] [row] r y) [] in
 tl z=[] /\ exists m, visible z=(m,(y-2)%N,None,None).
Proof.
 intros z. split;[reflexivity|]. unfold z. cbn [cleared zoneT]. unfold empty_row.
 rewrite visible_row. eexists. reflexivity.
Qed.
Lemma after_short k j :
 4<=k -> openingFour k j ->
 firstReturn k j=line k 4 (refreshed 2 (firstToken k j)) [].
Proof.
 intros K O.
 pose proof (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) O) as R.
 change (rootShape k 4 (firstReturn k j)) in R.
 destruct (single_visible (descriptor k) (requestRow k j) (atDate k 3)
    (Z.to_N (firstValue k j))) as (T & m & Y).
 change (tl (firstReturn k j)=[]) in T.
 change (visible (firstReturn k j)=(m,(Z.to_N (firstValue k j)-2)%N,None,None)) in Y.
 assert (V:(Z.to_N (firstValue k j)-2)%N=N.of_nat (firstToken k j-2))
    by (unfold firstToken;lia).
 rewrite V in Y.
 destruct R as (rs & G & a & b & t & E & _ & W & _).
 rewrite E in T,Y. rewrite visible_row in Y. change (t=[]) in T.
 injection Y as _ U X L. subst G a b t. rewrite E,W. reflexivity.
Qed.
End lin3e559_return.

Module lin3e595_handoff.
Import lin3e42_fast lin3r_rules lin3e223_place lin3e549_bounds lin3e550_scale lin3e505_step lin3e540_entry lin3e227_start lin3e540_blocks lin3e476_step
 lin3e34_tr lin3e558_chain lin3e525_depth lin3e514_link lin3e514_place lin3e512_turn lin3e559_bill lin3e559_return lin3e559_prefix lin3e20_zone lin3e233_train
 lin3e224_cross lin3e371_drain lin3e371_end lin3e373_return lin3e366_train lin3e230_fire lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Section Far. Context {ic:lin3e476_step.Far}.
Local Open Scope Z_scope.
Lemma regular_load ka v : (4<=ka)%nat -> loaded ka v ->
 lin3h17_base.loadedW ka v.
Proof.
 intros K Low. unfold loaded in Low. unfold lin3h17_base.loadedW.
 assert (D:(third ka+4<=S (jump_at ka))%nat).
 { unfold jump_at,jumpSize,sizeD,z3,throughD,endHeight,third,qHigh,upperP,Pnx. lia. }
 pose proof (quad_le _ _ D) as B. rewrite quad_plus in B. change (p4 4) with 256 in B.
 assert (H:(upperP ka+upperP ka+7<=third ka)%nat) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (third ka)). split;lia.
Qed.
Local Open Scope nat_scope.
Lemma regular_seven k v : 4<=k -> loaded k v ->
 bills k 4 7 (line k 4 (refreshed 2 v) []) (line k 11 (lastRow k 4 (refund k 2)) [placed k 2 v]).
Proof.
 intros K L. exact (proj1 (@lin3h17_e595_handoff.seven_calls false k v K (safe_early k 11 K ltac:(lia)) (regular_load k v K L))).
Qed.
Theorem regular_prefix k j :
 4<=k -> openingFour k j -> loaded k (firstToken k j) ->
 exists z, schedule k 0 (callDate 0) true (firstHeight k) (zStart k j) false (jump_at k) z /\
   tl z=firstAbove k j.
Proof.
 intros K O L. set (v:=firstToken k j) in *.
 set (t:=lastRow k 4 (refund k 2)).
 pose proof (regular_seven k v K L) as T.
 exists (line k 11 t [placed k 2 v]). split;[|reflexivity].
 unfold openingFour in O. rewrite (after_short k j K O) in O.
 exact (row_join _ _ 0 4 7 _ _ _ _ _ _ _ _ _ O (regular_schedule _ _ _ _ _ T false (jump_at k))).
Qed.
End Far.
End lin3e595_handoff.

Module lin3e614_tower.
Import lin3e582_flow lin3e583_pass lin3e614_free.
Local Open Scope nat_scope.
Lemma relabel P f h q a p z b w c e :
 routeActions P f h q a p z b p w -> routeActions P f h q c e z c e w.
Proof.
 revert h a z. induction q as [|q IH];intros h a z T.
 - destruct T as (_ & _ & ->). repeat split.
 - destruct T as (y & i & t & A & B).
   assert (J:i=p) by (pose proof (lin3e583_start.route_steps _ _ _ _ _ _ _ _ _ _ B);
     pose proof (route_order _ _ _ _ _ _ _ _ A);lia). subst i.
   exists c,e,t. split;[exact (ascendAt _ _ _ _ _ _ (flat_action _ _ _ _ _ _ _ _ A eq_refl))|].
   exact (IH _ _ _ B).
Qed.
End lin3e614_tower.

Module lin3e602_step.
Import Individual62.
Local Open Scope nat_scope.
Lemma debit f t : (0<=t)%Z -> Z.to_nat (Z.of_nat f-t)<=f.
Proof. lia. Qed.
End lin3e602_step.

Module lin3e407_ledger.
Import Individual62 lin3r_rules lin3e105_skel lin3e366_drop lin3e366_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bill_mod z p I : (billD z (valueD p I) mod 4=0)%Z.
Proof. unfold billD,valueD. rewrite p4S'. lia. Qed.
End lin3e407_ledger.

Module lin3e606_debit.
Import lin3e529_rows lin3e529_join lin3e407_ledger lin3e203_ret lin3e366_train lin3e279_rows lin3e602_drive.
Local Open Scope nat_scope.
Lemma price_mod ds ss r e :
 (snd (quote ds ss r e) mod 4=0)%Z.
Proof. apply bill_mod. Qed.
Lemma back_mod ds ss r e f :
 (2*power (sizeD (child_size ds) (e-2))<=Z.of_nat f)%Z ->
 fundedResult ds ss r e ->
 Z.to_nat (Z.of_nat f-snd (quote ds ss r e)) mod 4=f mod 4.
Proof.
 intros F (_ & C). eapply gap_mod;[|exact (price_mod ds ss r e)].
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
End lin3e606_debit.

Module lin3e606_visit.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3e491_instances lin3e532_budget lin3e582_step lin3e602_drive
 lin3e227_relay lin3e529_join lin3e529_rows lin3e540_visit lin3e578_move lin3e582_flow lin3e525_relay lin3e571_last lin3e582_cap lin3e602_step
 lin3e606_debit lin3e540_touch.
Local Open Scope nat_scope.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward balanceAt quote.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_visit n Fb bare u f Q a p z b e w c :
 let k:=level n in let i:=reserve_at bare u in
 roomAt n Q -> e+3<=i ->
 routeAt (upperP k) (atDate k Q) a p z b e w ->
 measured n Fb bare u f Q a p z c ->
 (a=true -> b=false -> lastPrice e w) /\
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->+ dst /\ measured n Fb bare u g (S Q) b e w dst.
Proof.
 intros k i Room Credit V. destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
 - intros (M & R & Eq & F). split;[congruence|].
   destruct (lin3e578_move.free_up n Fb R Q z w c Room F A) as (s & Y & X).
   exists f,s. split;[lia|]. split;[reflexivity|]. split;[exact Y|]. split;[exact M|].
   exists R. exact (conj Eq X).
 - intros (Money & R & Store & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   destruct (path_stop _ _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n Fb R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   split.
   { intros _ _. exact (path_last _ _ _ _ _ _ _ Stop
       (path_price k 1 d ds row ss _ p ltac:(unfold k,level;lia) D Stop Scale Paid)). }
   exists (Z.to_nat (Z.of_nat f-snd (quote a b (balanceAt k (20+8*Q) (3+2*Q)) p))),dst.
   split.
   + apply debit. exact (proj1 (proj2 Paid)).
   + split;[exact (back_mod _ _ _ _ _ Funds Paid)|]. split;[exact (progress_trans _ _ _ _ A B)|].
     split;[exact (credit_back _ _ _ _ _ _ _ G Money Paid)|].
     exists T. exact (conj Eq Out).
 - intro F. split;[congruence|]. exact (marked_drive n Fb Q ds ss C x v c p bare u f Room Space Credit Scan F).
Qed.
End Far.
End lin3e606_visit.

Module lin3e606_run.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e602_drive lin3e583_pass lin3e583_start lin3e525_depth
 lin3e525_relay lin3e606_visit.
Local Open Scope nat_scope.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward lin3e227_relay.balanceAt lin3e529_rows.quote.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_run n Fb bare u f Q q a p z b e w c :
 let k:=level n in let I:=reserve_at bare u in
 (0<q -> lin3e525_relay.roomAt n (Q+q-1)) -> e+3<=I ->
 routeActions (upperP k) (atDate k) Q q a p z b e w ->
 measured n Fb bare u f Q a p z c ->
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->* dst /\ measured n Fb bare u g (Q+q) b e w dst.
Proof.
 revert f Q a p z c. induction q as [|q IH];intros f Q a p z c k I L Cap A Y.
 - destruct A as (-> & -> & ->). rewrite Nat.add_0_r. exists f,c.
   exact (conj (le_n _) (conj eq_refl (conj (evstep_refl _ _) Y))).
 - destruct A as (g & h & t & V & F).
   pose proof (route_steps _ _ _ _ _ _ _ _ _ _ F) as H.
   specialize (L ltac:(lia)).
   pose proof (earlier_room n Q (Q+S q-1) ltac:(lia) L) as R.
   destruct (proj2 (marked_visit n Fb bare u f Q a p z g h t c R ltac:(lia) V Y))
     as (f1 & s & U & R1 & D & E).
   replace (Q+S q) with (S Q+q) in L |- * by lia.
   destruct (IH f1 (S Q) g h t s (fun _=>L) Cap F E) as (f2 & dst & W & R2 & P & B).
   exists f2,dst. split;[lia|]. split;[exact (eq_trans R2 R1)|]. split;[|exact B].
   eapply evstep_trans;[|exact P]. apply progress_evstep. exact D.
Qed.
End Far.
End lin3e606_run.

Module lin3e582_visit.
Import lin3e221_loop lin3e223_place lin3e476_step lin3e525_relay lin3e525_depth lin3e540_touch lin3e571_last lin3e582_flow lin3e583_pass
 lin3e602_drive lin3e606_visit lin3e606_run.
Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem route_price n Fb bare u f c q a h t p z e w :
 let k:=level n in let i:=reserve_at bare u in roomAt n q -> e+3<=i ->
 routeActions (upperP k) (atDate k) 0 q a h t true p z ->
 routeAt (upperP k) (atDate k q) true p z false e w ->
 measured n Fb bare u f 0 a h t c -> lastPrice e w.
Proof.
 intros k i Room Cap A V M. pose proof (route_order _ _ _ _ _ _ _ _ V).
 destruct (marked_run n Fb bare u f 0 q a h t true p z c
    (fun _=>earlier_room n (0+q-1) q ltac:(lia) Room) ltac:(fold i;lia) A M)
    as (g & s & _ & _ & _ & T).
 exact (proj1 (marked_visit n Fb bare u g q true p z false e w s Room Cap V T) eq_refl eq_refl).
Qed.
End Far.
End lin3e582_visit.

Module lin3e513_seed.
Local Open Scope nat_scope.
Notation firstRow := (@lin3h16_e513_seed.firstRow false).
Notation first_shape := (@lin3h16_e513_seed.first_shape false).
End lin3e513_seed.

Module lin3e595_gate.
Local Open Scope nat_scope.
Notation paymentWidth := (@lin3x15_pay.payWidth false).
End lin3e595_gate.

Module lin3e595_stop.
Import lin3e230_cost lin3e42_fast lin3e525_tick lin3e257_gate lin3e227_relay lin3e230_tight lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place
 lin3e550_scale lin3e526_stop lin3e503_direct lin3e504_hist lin3e20_zone lin3e557_band lin3e504_class lin3e505_step lin3e546_all lin3e255_tick lin3e513_gap
 lin3e391_range lin3e232_upper lin3e230_fire lin3e508_dist lin3e224_cross lin3e370_initial lin3e371_drain lin3e371_end lin3e372_range lin3e221_loop
 lin3e366_join lin3e513_arrive lin3e506_start lin3e526_test lin3e513_seed lin3e512_range lin3e273_merge lin3e595_gate lin3e595_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3h15_e504_hist.due thirdGap.
Local Transparent lin3h16_e512_range.payout.
Lemma priced_limits n j :
 let ka:=level n in (4<=ka)%nat -> lin3e506_start.reserve ka j ->
 Z.of_nat j<=2*lin3e513_gap.saved ka 0 j /\ 2*lin3e513_gap.saved ka 0 j<p4 (third ka).
Proof.
 intros ka K [Y U].
 pose proof (wideD ka) as [W _].
 assert (D:(upperP ka+upperP ka+7<=throughD ka (depthD ka))%nat)
   by (unfold throughD,endHeight,qHigh;lia).
 pose proof (quad_le _ _ D) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (upperP ka)).
 assert (L:2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat j)
   by (rewrite quad_step in Y;nia).
 pose proof (safe_early ka 3 K ltac:(lia)) as S0.
 pose proof (lin3e288_class.max_width _ (root_ok ka 0 0 0 ltac:(lia))) as Mw. change (4*M2K ka<=4^Z.of_nat (upperP ka)) in Mw.
 destruct (actual_range ka 0 0 3 K ltac:(lia) S0 eq_refl) as [D0 D2]. assert (D1:4*exitPay ka 0 0<=4^Z.of_nat (upperP ka)) by lia.
 destruct (actual_range ka 1 1 3 K ltac:(lia) S0 eq_refl) as [E0 E2]. assert (E1:4*exitPay ka 1 1<=4^Z.of_nat (upperP ka)) by lia.
 unfold lin3h16_e513_gap.saved. rewrite lock_value.
 pose proof (lower_at _ _ _ _ (regA_PL ka 1 ltac:(lia)) L D0 E1) as B.
 pose proof (frozen_upper ka j _ _ ltac:(lia) D1 E0) as C. cbv zeta in C.
 pose proof (scale_sep n _ (regular_scale n)) as A. cbv zeta in A. fold ka in A.
 split;[exact B|].
 change (2*thirdGap (upperP ka) (frozen (upperP ka) j (exitPay ka 0 0) (exitPay ka 1 1))<p4 (third ka)).
 clear - A C U. lia.
Qed.
Local Open Scope nat_scope.
Definition firstD ka := root ka (paymentWidth ka 0) (paymentWidth ka 0) 3.
Local Opaque Z.of_nat N.of_nat lin3e93_sweep.p4.
Lemma priced_stop n j :
 let ka:=level n in let row:=requestRow ka j in let d:=firstD ka in
 4<=ka -> lin3e506_start.reserve ka j -> fundsAt ka 3 (firstRow ka j) ->
 stops d [] row [] (balanceAt ka 44 9).
Proof.
 intros ka row d K R F. unfold row,lin3h16_e526_test.requestRow. rewrite first_shape in F |- *.
 rewrite <-third_date. set (rs:=writes ka 3 2) in *.
 assert (U:5<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (K6:4<=ka) by lia.
 pose proof (safe_early ka 3 K6 ltac:(lia)) as S0.
 pose proof (proj1 (limit_iff _ _ K6) S0) as H.
 destruct (all_dates ka 3 2 0%N (Some 0%N) (Some 0%N) K6 H (conj eq_refl eq_refl)) as [Law Merge].
 change (merge_test (upperP ka) (D02K ka) (payout ka 0)) in Merge.
 destruct (regular_lands ka 0 K (at_four ka 0 K6 S0)) as ((L & V & W) & Tight).
 destruct (priced_limits n j K6 R) as [A B]. fold ka in A,B.
 pose proof (last_out ka 3 2 K6 ltac:(lia)) as E.
 fold rs in E.
 assert (E0:exitPay ka 3 2=payout ka 0) by reflexivity. rewrite E0 in E.
 assert (X:outR d (due ka 3) (length rs)=payout ka 0).
 { unfold rs,lin3h15_e504_class.writes. rewrite length_map,length_seq. unfold lin3h16_e512_range.payout,lin3h15_e505_pay.exitPay,outR. reflexivity. }
 cbn [stops lin3h15_e505_step.frame]. fold rs.
 split.
 - split.
   + split.
     * exact (conj (root_ok ka (paymentWidth ka 0) (paymentWidth ka 0) 3 ltac:(lia))
         (conj (Nat.le_trans 4 5 _ ltac:(lia) U) Law)).
     * change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka 3) rs) /\
          lastPaid (upperP ka) (due ka 3) rs=outR d (due ka 3) (length rs)).
       unfold lastPaid. rewrite E,X. auto.
   + split;[exact F|]. rewrite X. split.
     * split;[exact L|]. split;[exact V|]. unfold lin3e273_merge.gate. apply Bool.orb_true_iff. left. exact W.
     * change (0<=lin3e513_gap.saved ka 0 j)%Z. lia.
 - split;[exact U|]. exact (conj Tight B).
Qed.
Local Transparent Z.of_nat N.of_nat lin3e93_sweep.p4.
End lin3e595_stop.

Module lin3e595_return.
Import Individual62 lin3e41_tow lin3e257_gate lin3e255_tick lin3e525_plan lin3e548_count lin3e550_scale lin3e540_entry lin3e540_touch lin3e526_stop
 lin3e281_clear lin3e227_start lin3e540_start lin3e540_visit lin3e476_step lin3e20_zone lin3e221_loop lin3e558_chain lin3e559_bill lin3e525_depth
 lin3e525_entry lin3e526_test lin3e513_seed lin3e373_cost lin3e529_join lin3e529_rows lin3e506_start lin3e595_stop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma regular_inputs n j :
 let k:=level n in 4<=k -> lin3e506_start.reserve k j ->
 bills k 0 3 (zStart k j) (zoneT [firstD k] [requestRow k j] []) /\
 stops (firstD k) [] (requestRow k j) [] (atDate k 3).
Proof.
 intros k K B. assert (K6:4<=k) by lia. pose proof (proj1 B) as Y.
 pose proof (first_funds k j ltac:(lia) Y) as F.
 assert (C:calls k 0 3 (initialFields j) [] (firstRow k j) []).
 { exists (@nil lev). split;[reflexivity|]. exists (@nil lev). split;[reflexivity|].
   exists (@nil lev). split;[reflexivity|]. split;reflexivity. }
 destruct (@lin3x03_u_e595_bills.priced_bills false k 0 3 (initialFields j) [] (firstRow k j) [] K6 (safe_early k 3 K6 ltac:(lia))
    (conj eq_refl eq_refl) F C) as (Pay & _ & Funds).
 exact (conj Pay (priced_stop n j K B Funds)).
Qed.
Import lin3e41_inv.
Lemma same_quote k s r e :
 quote [descriptor k] [s] r e=quote [firstD k] [s] r e.
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];cbv beta iota zeta delta [quote outR lin3h16_e526_test.descriptor firstD root d2T dP dlam dkap];reflexivity.
Qed.
Lemma same_rows k s r e :
 newRows [descriptor k] [s] r e=newRows [firstD k] [s] r e.
Proof.
 unfold newRows. rewrite same_quote. cbn [cleared zoneT]. unfold empty_row. reflexivity.
Qed.
Theorem regular_opening n j :
 let k:=level n in 4<=k -> lin3e506_start.reserve k j -> openingFour k j.
Proof.
 intros k K B. destruct (regular_inputs n j K B) as [Pay Stop].
 unfold openingFour,firstReturn. rewrite same_rows.
 exact (before_visit k 0 3 true (firstHeight k) _ _ _ _ _ Pay
    (turnShort _ _ (firstD k) [] (requestRow k j) [] (firstHeight k)
      eq_refl Stop (scales_jump k))).
Qed.
Import lin3e560_gap lin3e559_prefix lin3e559_return lin3e582_flow lin3e582_visit lin3e602_plan lin3e571_last lin3e216_room lin3e602_drive.
Theorem regular_priced n Fb bare u f j c :
 let k:=level n in 4<=k -> jump_at k+3<=reserve_at bare u -> lin3e506_start.reserve k j ->
 measured n Fb bare u f 0 true (firstHeight k) (zStart k j) c ->
 strongPrice (jump_at k) (firstToken k j).
Proof.
 intros k K L H Initial.
 destruct (regular_inputs n j K H) as (Pay & Stop).
 pose proof (prefix_actions _ _ _ _ _ _ _ _ _
   (regular_schedule k 0 3 _ _ Pay true (firstHeight k))) as P.
 pose proof (route_price n Fb bare u f c 3 _ _ _ _ _ _ _
    (lin3e548_count.early_room n 3 ltac:(lia)) L P
    (shortAt _ _ (firstD k) [] (requestRow k j) [] (firstHeight k)
      eq_refl (previous_short _ _ _ _ _ Stop) (scales_jump k)) Initial) as Paid.
 rewrite <-same_rows in Paid.
 destruct (single_visible (descriptor k) (requestRow k j) (atDate k 3)
    (Z.to_N (firstValue k j))) as (T & m & Y).
 destruct (price_single _ _ Paid T) as (m' & y & W & Cost).
 change (lin3e551_read.visible (firstReturn k j)=(m,(Z.to_N (firstValue k j)-2)%N,None,None)) in Y.
 change (lin3e551_read.visible (firstReturn k j)=(m',N.of_nat (y-2),None,None)) in W.
 rewrite Y in W. injection W as _ E.
 pose proof (compare_p4 1 (S (jump_at k)) ltac:(lia)) as Lo.
 change (4<=lin3e93_sweep.p4 (S (jump_at k)))%Z in Lo.
 change (strongPrice (jump_at k) y) in Cost.
 replace (firstToken k j) with y;[exact Cost|].
 unfold firstToken,strongPrice in *. clear - E Lo Cost. lia.
Qed.
End Far.
End lin3e595_return.

Module lin3e490_ten.
Import Individual62 lin3r_rules lin3e35_kap lin3e78_old lin3e137_cnt lin3m2_ahalf lin3e221_place lin3e494_place lin3e494_step lin3e361_train lin3e361_zero
 lin3e9_inv lin3e484_both lin3e212_merge lin3e360_open lin3e361_end lin3e362_room lin3e362_count lin3e485_same lin3e485_clock lin3e486_front lin3e494_front
 lin3e220_merge lin3e20_zone lin3e213_pair lin3e365_merge lin3e490_anchor lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem spend_saved m Fb R v h c b :
 let ka:=S m+2 in
 4<=ka -> saved ka v c b ->
 let g:=gap_at_six ka in
 4100<=reserve10 ka /\
 at_eight m Fb R b h -[tm]->+
 placed ka 8 1 (from_index m Fb 10) (reserve10 ka) (frozen10 m R g b h).
Proof.
 intros ka K (_ & _ & _ & F & _ & E & _) g.
 fold g in F,E.
 destruct (counter_exact _ _ _ F E) as (Y & T).
 change (29*p4 (tailSize (PK ka))<=start_count ka)%Z in T.
 change (Z.of_nat (countE (PK ka) g b)=start_count ka) in Y.
 set (m0:=countE (PK ka) g b) in Y.
 assert (F0:sufficient ka m0).
 { refine (funds_above ka (tailSize (PK ka)) _ ltac:(lia) _ _ _).
   - unfold tailSize. destruct F. lia.
   - unfold tailSize. destruct F. lia.
   - pose proof (lin3e213_train.four_pos (tailSize (PK ka))). lia. }
 destruct (early_placement ka 6 0 m0 (from_index m Fb 10) (frozen10 m R g b h)
    K ltac:(lia) ltac:(lia) F0) as (W & _ & Run).
 assert (J:from_index m Fb 8=two_in ka 6 (from_index m Fb 10)).
 { unfold from_index. replace (cntA m false-8) with (S (S (cntA m false-10)))
   by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity. }
 assert (G:gapAfter ka 8 0 m0=reserve10 ka).
 { unfold gapAfter,reserve10,expense,fixedCost,charge_at. rewrite Y. change (2+0) with 2. f_equal. ring. }
 change (6+2) with 8 in W,Run. rewrite G in W,Run. split;[exact W|].
 unfold returned,m0 in Run. change (stripe ka 6 0) with [Z.to_N (amount ka 6)] in Run.
 rewrite <-J in Run.
 rewrite (walkS_chr _ _ (N.of_nat (5+countE (PK ka) g b)) _ (3+countE (PK ka) g b)
   ltac:(rewrite Nat2N.id;(clear - g ka;lia))) in Run.
 change (btoks [Z.to_N (amount ka 6)]) with [2;N.to_nat (Z.to_N (amount ka 6))] in Run.
 replace (N.to_nat (Z.to_N (amount ka 6))) with (Z.to_nat (amount ka 6)) in Run by lia.
 exact Run.
Qed.
Theorem saved_merge m Fb R v h c b :
 let ka:=S m+2 in
 4<=ka -> saved ka v c b ->
 let g:=gap_at_six ka in let w:=reserve10 ka in
 4100<=w /\ exists rho u, paidM ka 10 3 rho u /\
 at_eight m Fb R b h -[tm]->+
 mergedM ka (from_index m Fb 12) (stripe ka 10 1) w
    (WOv (sizeM ka) *> [S0]^^(remainE (PK ka) g b) *> suffix12 m R h) rho u.
Proof.
 intros ka K X g w.
 destruct (spend_saved m Fb R v h c b K X) as (W & Path).
 fold ka g w in Path.
 assert (J:from_index m Fb 10=two_in ka 8 (from_index m Fb 12)).
 { unfold from_index. replace (cntA m false-10) with (S (S (cntA m false-12)))
   by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);(clear - H K ka;lia)). reflexivity. }
 rewrite J in Path. split;[exact W|].
 destruct (stripe_merge ka 8 1 w (from_index m Fb 12) (frozen10 m R g b h) K ltac:(lia) ltac:(lia) W)
   as (rho & u & T & Run).
 exists rho,u. split;[exact T|].
 assert (E:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia).
 rewrite <-E. eapply progress_trans;[exact Path|exact Run].
Qed.
End lin3e490_ten.
