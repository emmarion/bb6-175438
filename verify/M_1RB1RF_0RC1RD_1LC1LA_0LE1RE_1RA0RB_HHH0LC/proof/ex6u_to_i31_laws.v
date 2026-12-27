(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_bounds_to_dash e208_to_e371_end e213_to_e220_choice
 e213_to_e221_partial e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e272_to_e501_sheet e272_to_h69_last
 e27_to_e28_merge e27_to_e38_up e290_to_e549_weight e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge
 e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e536_to_e564_small e544_to_h24_row e547_to_h17_limit e558_to_h89_step e570_to_e617_path
 e577_to_h36_gate e610_to_h07_all e639_to_h12_origin e645_to_x17_dig e697_to_h22_four e74_to_e196_spill e774_to_xf2_cut e84_to_zq_form
 e92_to_e509_factor ex6_to_h24_blank ex6u_to_i31_tower h10_to_h24_exit h17_to_h17_e595_range h18_to_h32_touch h20_to_h30_restart h32_to_x21_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3ex6u_c_h31_full.
Import Znumtheory Zpow_facts lin3h30_ladder lin3e39_inst lin3e27_geo lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Lemma mass_le ka c1 c2 b d : (7<=ka)%nat -> @rootLimit true ka 40 ->
 mass ka c1 b -> mass ka c2 d -> c1<=c2 -> b<=d.
Proof.
 intros K H A B O. pose proof (@lin3ex6u_c_h24_two.mass_sign true ka K H) as Ms. pose proof lam3_four as L4.
 unfold massAt in A,B. unfold vL in A at 1. unfold vL in B at 1.
 match type of Ms with 0<= ?f0 * ?m0 => revert A B Ms L4;generalize lam3;generalize (kap3K ka);generalize m0;generalize f0 end.
 intros f m k l A B Ms L.
 assert (X:0<=(c2-c1)*(f*m)) by (apply Z.mul_nonneg_nonneg;[lia|exact Ms]).
 apply (Z.mul_le_mono_pos_l _ _ (l-1));[lia|].
 replace ((l-1)*d) with ((l-1)*d+k-k) by ring. rewrite B.
 replace ((l-1)*b) with ((l-1)*b+k-k) by ring. rewrite A.
 apply Z.le_0_sub. match goal with |- 0 <= ?e0 => replace e0 with ((c2-c1)*(f*m)) by ring end. exact X.
Qed.
End lin3ex6u_c_h31_full.

Module lin3ex6u_c_x06_w_h18_touch.
Import Znumtheory Zpow_facts lin3e223_place lin3e227_relay lin3e512_turn lin3e505_clock lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step
 lin3h16_e512_turn lin3h17_limit lin3h17_e512_turn lin3e41_tow lin3e20_zone lin3e34_tr lin3h13_zone lin3e288_reserve lin3e558_action lin3e540_cross
 lin3h15_e505_pay lin3h16_e507_seq lin3e42_fast lin3e255_tick lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e258_forecast lin3e257_budget
 lin3e240_guard lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e281_clear lin3e280_gap lin3e537_cross lin3e306_gap lin3e299_loose
 lin3h18_touch.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma call_touch ka d G w v p g :
 let C:=Pnx (upperP ka) in let q:=PEof C in let x:=callAmount ka d G in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 7<=ka -> @lin3h17_e546_gate.rootLimit true ka (2*d+3) ->
 rich (upperP ka) G -> ordinary (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G) ->
 dP w=C -> loneAdmission w x -> lin3e306_gap.short_gap C v -> scales4 q p ->
 exists d0, dP d0=upperP ka /\
  lin3e540_cross.descend (upperP ka) [d0] [@lin3h15_e505_step.frame true ka (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G)]
    (balanceAt ka (17+8*(2*d+3)) (2+2*(2*d+3))) C x v /\
  testAtD (upperP ka) (balanceAt ka (17+8*(2*d+3)) (2+2*(2*d+3))) false (S p) g
   (@lin3h15_e505_step.line true ka (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G) [loose C v])
   true (finalSize q p) (Z.to_nat (rest4 q p D g))
   (@lin3h15_e505_step.line true ka (2*d+4) (startRow (S (S d)) (@refund true ka d)) (fresh (Z.to_nat (credit4 q p D B)))).
Proof.
 intros C q x D B K H F O Hw Adm Sh Sc.
 destruct (@lin3h18_call.call_row true ka d G ltac:(lia) H F O) as (h & FR).
 set (d0:=root ka h h 3) in *. exists d0. split;[reflexivity|].
 pose proof (row_charged _ _ _ _ _ FR) as Ch.
 destruct FR as ((Bu & Fm & L) & J & Pay).
 rewrite (@lin3h16_e512_turn.last_shape true ka d G). cbn [lin3h15_e505_step.frame lin3h15_e505_step.line].
 rewrite <-(due_line ka (2*d+3)).
 set (r:=@lin3h15_e504_hist.due true ka (2*d+3)) in *.
 set (rs:=@lin3h15_e504_class.writes true ka (2*d+3) (S (S d))) in *.
 set (gg:=@lin3h16_e507_seq.fee true ka d) in *. set (gf:=@lin3h16_e512_turn.far true ka d G) in *.
 set (s:=(rs,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some gg,Some gf):lst).
 assert (T:forecast d0 r (brief s)=x).
 { unfold x,callAmount. fold gg gf. unfold s. cbn [brief].
   change (further (dP d0) (outR d0 r (length rs)) gg gf=further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) gg gf).
   rewrite <-L. change (dP d0) with (upperP ka).
   exact (f_equal (fun t=>further (upperP ka) t gg gf) (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia))). }
 assert (De:lin3e540_cross.descend (upperP ka) [d0] [s] r C x v).
 { refine (lin3e540_cross.through d0 [] [] r rs _ gg gf C x v Ch _).
   change (lin3e540_cross.descend C [] [] (forecast d0 r (brief s)) C x v). rewrite T.
   pose proof (lin3e540_cross.touch w x v ltac:(rewrite Hw;exact (regA_PL ka 2 ltac:(lia))) Adm ltac:(rewrite Hw;exact Sh)) as Tc.
   rewrite Hw in Tc. exact Tc. }
 split;[exact De|].
 pose proof (touchD (upperP ka) r [d0] [s] C x v p g De Sc) as Te.
 change (testAtD (upperP ka) r false (S p) g (lvOf (upperP ka) s::[loose C v]) true (finalSize q p) (Z.to_nat (rest4 q p D g))
   (lvOf (upperP ka) (empty_row d0 r s (coin d0 r s))::fresh (Z.to_nat (credit4 q p D B)))) in Te.
 replace (empty_row d0 r s (coin d0 r s)) with (afterCarry (upperP ka) r rs gg) in Te
   by (unfold s,afterCarry,empty_row,coin;change (lastPaid (upperP ka) r rs) with (lastPaid (dP d0) r rs);rewrite L;reflexivity).
 unfold afterCarry in Te. change (dP d0) with (upperP ka) in Te.
 unfold rs,r in Te. rewrite (@lin3h15_e504_update.drop_row true ka (2*d+3) (S (S d)) (upperP ka) ltac:(lia) ltac:(lia)) in Te.
 assert (Y:lastPaid (upperP ka) (@lin3h15_e504_hist.due true ka (2*d+3)) (@lin3h15_e504_class.writes true ka (2*d+3) (S (S d)))=
   @lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) by exact (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia)).
 rewrite Y in Te. replace (2*d+4) with (S (2*d+3)) by lia. exact Te.
Qed.
End lin3ex6u_c_x06_w_h18_touch.

Module lin3h15_line.
Import lin3e505_clock lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan.
Theorem origin_bills ka Q q v z w z' :
 6<=ka -> 40+16*(Q+q)<=12*ka -> ordinary Q v -> @fundsAt true ka Q v ->
 @calls true ka Q q v z w z' ->
 @bills true ka Q q (@line true ka Q v z) (@line true ka (Q+q) w z') /\
 ordinary (Q+q) w /\ @fundsAt true ka (Q+q) w.
Proof. intros K. exact (@lin3e525_plan.generated_bills true ka Q q v z w z' ltac:(lia)). Qed.
End lin3h15_line.

Module lin3h16_open.
Import lin3e227_relay lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e233_mark lin3e201_apply lin3e506_start lin3e526_stop lin3e41_tow
 lin3e20_zone lin3e35_kap lin3e257_budget lin3e219_path lin3e197_dash lin3e224_cross lin3e226_train lin3e225_path lin3h13_zone lin3h15_e505_step
 lin3h15_e525_plan.
Local Opaque balanceAt.
Definition openRow ka y : fields :=
 @advance true ka 2 (@advance true ka 1 (@advance true ka 0 (initialFields y))).
Lemma open_calls ka y :
 @calls true ka 0 3 (initialFields y) [] (openRow ka y) [].
Proof.
 exists (@nil lev). split;[reflexivity|]. exists (@nil lev). split;[reflexivity|].
 exists (@nil lev). split;[reflexivity|]. split;reflexivity.
Qed.
Lemma tests_snoc P fn k : forall u a s g z b e h w b' e' h' w',
 testActionsD P fn u k a s g z b e h w -> testAtD P (fn (u+k)) b e h w b' e' h' w' ->
 testActionsD P fn u (S k) a s g z b' e' h' w'.
Proof.
 induction k as [|k IH];intros u a s g z b e h w b' e' h' w' T A.
 - destruct T as (-> & -> & -> & ->). rewrite Nat.add_0_r in A.
   exists b',e',h',w'. split;[exact A|repeat split].
 - destruct T as (a1 & s1 & g1 & z1 & T1 & T). exists a1,s1,g1,z1. split;[exact T1|].
   apply (IH (S u) _ _ _ _ _ _ _ _ _ _ _ _ T). replace (S u+k) with (u+S k) by lia. exact A.
Qed.
Lemma open_scales n : scales3 (third (level n)) (exitSize n-2).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold scales3,third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition stopsAt ka y (d:ldat) :=
 dP d=upperP ka /\
 lin3e526_stop.stops d [] (@frame true ka 3 (openRow ka y)) [] (balanceAt ka (17+8*3) (2+2*3)).
Import lin3e42_fast lin3e227_start lin3e20_zone lin3e227_room lin3e38_fin lin3e93_sweep lin3h15_e504_class lin3h15_e525_depth.
Local Opaque lin3e227_relay.balanceAt.
Lemma open_funds ka y :
 6<=ka -> (2048*(p4 (upperP ka)*p4 (upperP ka))<=Z.of_N (N.of_nat (y-2)))%Z ->
 @fundsAt true ka 0 (initialFields y).
Proof.
 intros K Y. unfold fundsAt,frame,initialFields,writes. cbn [map seq].
 apply large_B0;[exact (regA_PL ka 1 ltac:(lia))| |exact Y].
 pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka))-
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka))-
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
 change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z. unfold M2K,upperP. lia.
Qed.
Theorem open_rises ka y :
 8<=ka -> (2048*(p4 (upperP ka)*p4 (upperP ka))<=Z.of_N (N.of_nat (y-2)))%Z ->
 @bills true ka 0 3 (zStart ka y) (@line true ka 3 (openRow ka y) []) /\
 @fundsAt true ka 3 (openRow ka y).
Proof.
 intros K Y.
 destruct (lin3h15_line.origin_bills ka 0 3 (initialFields y) [] (openRow ka y) [] ltac:(lia) ltac:(lia)
   (conj eq_refl eq_refl) (open_funds ka y ltac:(lia) Y) (open_calls ka y)) as (B & _ & F).
 split;[exact B|exact F].
Qed.
End lin3h16_open.

Module lin3h16_exact.
Import lin3e227_relay lin3e34_tr lin3e41_tow lin3e20_zone lin3h11_token lin3h15_e505_step lin3e281_clear lin3h16_open.
Local Opaque balanceAt.
Definition exitRow ka y : lst := @frame true ka 3 (openRow ka y).
Definition exitGap ka y (d:ldat) (e f:nat) : nat :=
 gapT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2) f.
Definition exitZone ka y (d:ldat) (e:nat) : list lev :=
 zoneT [d] (cleared [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3))
   (Z.to_N (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)))) [].
End lin3h16_exact.

Module lin3h16_stop.
Import lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e201_apply lin3e20_zone lin3e35_kap lin3e219_path lin3e197_dash lin3e224_cross
 lin3e226_train lin3e225_path.
Local Opaque lin3e227_relay.balanceAt.
Lemma open_sizes n :
 7+(upperP (level n)+upperP (level n))<=exitSize n /\ exitSize n+3<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Import lin3e38_fin lin3e503_direct lin3e508_dist lin3e93_sweep lin3h14_open lin3h15_base lin3h15_e505_pay lin3h15_e505_turn lin3h15_e525_plan
 lin3h16_base lin3h16_e512_range lin3h16_e513_gap lin3h16_e526_test lin3h16_open.
Lemma origin_checks ka :
 9<=ka ->
 @canLand true ka 3 2 /\ merge_test (upperP ka) (D02K ka) (@payout true ka 0).
Proof.
 intro K.
 destruct (@lin3x03_u_e525_root.root_legacy true ka 3 (2,0%N,Some 0%N,Some 0%N) ltac:(lia) (conj eq_refl eq_refl)) as [A X].
 split.
 - intros j J. destruct (le_dec (@first_date true ka+j) 3) as [D|D].
   + exact (proj1 (@paid_since true ka 3 j ltac:(lia) ltac:(lia) D)).
   + apply A;lia.
 - destruct (le_dec (@first_date true ka+2) 3) as [D|D].
   + exact (proj2 (@paid_since true ka 3 2 ltac:(lia) ltac:(lia) D)).
   + apply X;lia.
Qed.
Lemma origin_limits n y :
 let ka:=level n in let e:=exitSize n in
 9<=ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z ->
 (Z.of_nat y<=2*@saved true ka 0 y /\ 2*@saved true ka 0 y<p4 (third ka))%Z.
Proof.
 intros ka e K [Y1 Y2]. destruct (open_sizes n) as [S1 S2]. fold ka e in S1,S2.
 pose proof (quad_le _ _ S1) as H1. rewrite (quad_plus 7),quad_plus in H1. change (p4 7) with 16384%Z in H1.
 pose proof (quad_le _ _ S2) as H2. rewrite quad_plus in H2. change (p4 3) with 64%Z in H2.
 pose proof (quad_pos (upperP ka)) as P0.
 assert (A:(p4 (upperP ka)<=p4 (upperP ka)*p4 (upperP ka))%Z) by nia.
 destruct (@saved_limits true ka 0 y ltac:(unfold spanW;lia) ltac:(lia)) as [B C].
 split;[exact B|lia].
Qed.
Theorem origin_stops n y :
 let ka:=level n in let e:=exitSize n in
 9<=ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z ->
 stopsAt ka y (@descriptor true ka).
Proof.
 intros ka e K Y. split;[reflexivity|].
 destruct (lin3h16_open.open_rises ka y ltac:(lia) (entry_funds n y (proj1 Y))) as [_ F].
 pose proof (@request_stops true n y ltac:(unfold spanW;fold ka;lia) (origin_checks ka K)
   (origin_limits n y K Y) F) as S.
 cbv zeta in S. fold ka in S. rewrite (@amount_at true ka 3) in S. exact S.
Qed.
End lin3h16_stop.

Module lin3h17_eleven.
Import Znumtheory Zpow_facts lin3e38_up lin3e93_sweep lin3e223_place lin3e227_relay lin3e230_fire lin3e508_dist lin3e560_gap lin3e512_turn
 lin3e514_refresh lin3h15_e504_update lin3h15_e505_step lin3h16_e512_turn lin3h16_e513_seed lin3h17_base lin3h17_limit lin3h17_e512_turn
 lin3h17_e514_place lin3e41_tow lin3e20_zone lin3e281_clear lin3h11_token lin3h16_open lin3h16_exact.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma exit_line ka y d e :
 6<=ka -> dP d=upperP ka ->
 exitZone ka y d e=
 @line true ka 4 (refreshed 2 (Z.to_nat (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)))) [].
Proof.
 intros K Hd. unfold exitZone. generalize (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)). intro tok.
 cbn [zoneT lin3e281_clear.cleared]. unfold lin3e281_clear.empty_row,exitRow.
 assert (Sh:openRow ka y=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (@lin3h16_e507_seq.fee true ka 0),Some (@lin3h16_e513_gap.lock true ka 0 y)))
   by exact (@lin3h16_e513_seed.first_shape true ka y).
 rewrite Sh. cbn [lin3h15_e505_step.frame]. unfold lin3e38_up.rsOf. cbn [fst]. rewrite Hd.
 rewrite <-(due_line ka 3).
 rewrite (@lin3h15_e504_update.drop_row true ka 3 2 (upperP ka) K ltac:(lia)).
 unfold lin3h15_e505_step.line,refreshed,startRow,lin3h15_e505_step.frame.
 replace (Z.to_N tok-2)%N with (N.of_nat (Z.to_nat tok-2)) by lia. reflexivity.
Qed.
Lemma token_loaded ka e v :
 2<=e -> strongPrice (S (e+third ka)) v -> loadedW ka v.
Proof.
 intros E [Lo _]. unfold loadedW.
 pose proof (quad_le (third ka+4) (S (S (e+third ka))) ltac:(lia)) as A. rewrite quad_plus in A. change (p4 4) with 256%Z in A.
 assert (H:upperP ka+upperP ka+7<=third ka) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_pos (third ka)). pose proof (quad_pos (upperP ka)).
 revert Lo A X H0 H1. generalize (p4 (S (S (e+third ka)))) (p4 (third ka)) (p4 (upperP ka)*p4 (upperP ka))%Z. intros;lia.
Qed.
Definition exitTok ka y (d:ldat) (e:nat) : nat :=
 Z.to_nat (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)).
Definition elevenZone ka (v:nat) : list lev :=
 @line true ka 11 (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v].
Local Opaque tokT gapT.
End lin3h17_eleven.

Module lin3h22_cycle.
Import Znumtheory Zpow_facts lin3h17_e512_turn lin3h18_touch lin3h20_cycle.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma amount_call_at ka u :
 callAmount ka (2*S u+2) (@lin3h17_e512_turn.refund true ka (2*u+2))=@lin3h22_values.amountAt true ka u.
Proof. rewrite call_amount. unfold lin3h22_values.amountAt. reflexivity. Qed.
Import lin3e221_loop lin3h18_cycle.
End lin3h22_cycle.

Module lin3h30_exit.
Import Znumtheory Zpow_facts lin3e227_relay lin3h15_e504_hist lin3h15_e525_plan.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma due_form ka Q : @lin3h15_e504_hist.due true ka Q = balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.
End lin3h30_exit.

Module lin3h30_seg.
Import Znumtheory Zpow_facts lin3e223_place lin3e560_gap lin3e20_zone lin3e41_fin lin3e525_tick lin3h22_blank lin3h30_restart.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma after_ready ka p tok : 3<=ka -> 2*Pnx (upperP ka)+5<=p -> lin3e560_gap.strongPrice p tok ->
 lin3e525_tick.readyGap (lin3e41_fin.d3K ka 0 0 0) (rowTwoAfter ka (N.of_nat tok)).
Proof.
 intros K HP Pr. unfold rowTwoAfter. replace (N.of_nat tok-2)%N with (N.of_nat (tok-2)) by lia.
 exact (fresh_ready ka p tok K HP Pr).
Qed.
Import lin3e221_loop lin3h17_limit lin3h22_values lin3h30_ladder.
Lemma after_ladder ka : 7<=ka ->
 @ladder true ka 4 0 [@lin3h22_values.amountAt true ka 4;(4*@lin3h22_values.amountAt true ka 4-3*@lin3h22_values.amountAt true ka 3)%Z].
Proof.
 intros K.
 split;[|split;[|exact I]].
 - unfold massAt. rewrite coef_zero.
   exact (@lin3ex6u_c_h22_values.amount_value true ka 4 ltac:(lia) (lin3h17_limit.origin_small ka (4*S (S 4)+3) ltac:(lia) ltac:(lia))).
 - unfold massAt. rewrite (coef_next 3 0 ltac:(lia)),!coef_zero.
   exact (@lin3ex6u_c_h22_values.mixed_value true ka 3 ltac:(lia) (lin3h17_limit.origin_small ka (4*S (S (S 3))+3) ltac:(lia) ltac:(lia))).
Qed.
End lin3h30_seg.

Module lin3h31_birth.
Import Znumtheory Zpow_facts.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lands_landing d x g : lin3e257_gate.lands d x g -> lin3e273_local.landing d x g.
Proof.
 intros (H1 & H2 & H3). split;[exact H1|]. split;[exact H2|].
 unfold lin3e273_merge.gate. rewrite H3. reflexivity.
Qed.
Local Opaque lin3e38_k2.kap2K lin3e257_exit.exitR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e229_hit.hitValue lin3e257_div.token lin3e257_div.bill
 lin3e230_cost.thirdGap lin3e227_upper.tollL.
End lin3h31_birth.

Module lin3h31_seg.
Import Znumtheory Zpow_facts lin3e221_loop lin3e216_room lin3e93_sweep lin3e560_gap lin3e20_zone lin3e299_loose lin3e41_fin lin3e213_train
 lin3e288_reserve lin3e42_fast lin3h22_values.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma price_room ka z tok : 9<=ka -> 4*lin3e514_deficit.upstairs ka+12<=S z -> lin3e560_gap.strongPrice z tok ->
 lin3e288_reserve.rich (lin3e514_deficit.upstairs ka) (N.of_nat tok-2) /\
 (lin3e227_upper.tollL (Pnx (lin3e514_deficit.upstairs ka))+9*p4 (S (Pnx (lin3e514_deficit.upstairs ka)))<=Z.of_N (N.of_nat tok-2))%Z.
Proof.
 intros K Hz [Lo Hi]. set (C:=lin3e514_deficit.upstairs ka) in *.
 assert (R:lin3e42_fast.RegA C) by exact (lin3e42_fast.regA_PL ka 2 ltac:(lia)).
 pose proof (lin3e299_loose.toll_room (Pnx C) (proj2 (proj2 R))) as T1.
 pose proof (lin3e216_room.compare_p4 (S (Pnx C)+3) (S z) ltac:(unfold Pnx;lia)) as D1.
 rewrite lin3e214_end.p4plus in D1. change (p4 3) with 64%Z in D1.
 pose proof (lin3e216_room.compare_p4 (C+C+7) (S z) ltac:(lia)) as D2.
 rewrite !lin3e214_end.p4plus in D2. change (p4 7) with 16384%Z in D2.
 pose proof (lin3e213_train.four_pos C) as PC. pose proof (lin3e213_train.four_pos (S (Pnx C))) as PD.
 assert (X:(1<=p4 C*p4 C)%Z) by nia.
 unfold lin3e288_reserve.rich.
 revert T1 D1 D2 X PD Lo. generalize (p4 C*p4 C)%Z,(p4 (S z)),(p4 (S (Pnx C))),(lin3e227_upper.tollL (Pnx C)). clear. intros. lia.
Qed.
End lin3h31_seg.

Module lin3h56_blank.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3e230_fire lin3e20_zone lin3e224_cross lin3e225_path lin3e226_space
 lin3e226_train lin3e219_path lin3e201_apply.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma sizes_gap20 n : exitSize n+20<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
End lin3h56_blank.

Module lin3x06_base.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3h07_all lin3e93_sweep lin3e227_relay lin3h05_origin lin3h07_free lin3h09_side lin3e230_fire
 lin3h15_e505_step lin3h15_e525_depth lin3e233_mark lin3e233_train lin3e41_tow lin3e279_rows lin3e226_space lin3e223_place lin3e34_tr lin3h16_open
 lin3h16_exact lin3h17_prefix lin3h13_start lin3h13_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Theorem stop_three n y f d :
 let ka:=level n in let e:=lin3e226_space.exitSize n in
 stopsAt ka y d ->
 testActionsD (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) 3 1 true e f (@lin3h15_e505_step.line true ka 3 (openRow ka y) [])
   false (e+third ka+3) (exitGap ka y d e f) (exitZone ka y d e).
Proof.
 intros ka e [Hd St].
 pose proof (open_scales n) as Sc. fold ka e in Sc.
 assert (J:child_size [d]=third ka) by (cbn [child_size];rewrite Hd;reflexivity).
 pose proof (stopD (upperP ka) (balanceAt ka (17+8*3) (2+2*3)) d [] _ [] (e-2) f Hd St
   ltac:(rewrite J;exact Sc)) as A.
 cbv zeta in A. rewrite J in A.
 replace (S (S (e-2))) with e in A by (unfold scales3 in Sc;lia).
 replace (3+z3 (third ka) (e-2)) with (e+third ka+3) in A by (unfold z3,scales3 in *;lia).
 change (zoneT [d] [@lin3h15_e505_step.frame true ka 3 (openRow ka y)] []) with [lvOf (dP d) (@lin3h15_e505_step.frame true ka 3 (openRow ka y))] in A.
 rewrite Hd in A at 1.
 exact (tests_snoc (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) 0 3 _ _ _ _ _ _ _ _ _ _ _ _
   (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) A).
Qed.
End lin3x06_base.

Module lin3i28_link.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e560_gap lin3e288_reserve lin3h24_row lin3h30_ladder lin3e40_l3 lin3e271_full
 lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e525_tick lin3h22_values lin3e299_loose lin3e227_upper lin3e257_div lin3e41_fin
 lin3h32_rows lin3h24_nine.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT lin3e227_relay.balanceAt lin3e242_fall.rest4
 lin3e242_fall.credit4.
Section Link.
Variable n:nat.
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Variables kc jc kk:nat.
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation carriesR := lin3h24_row.carries.
Local Notation amt u := (@lin3h22_values.amountAt true (level n) u).
Local Notation up := (lin3e514_deficit.upstairs (level n)).
Local Notation d9 := (lin3e41_fin.d3K (level n) 0 0 0).
Definition carryLaw : Prop := forall (tok p:nat), 2*C+6<=p -> p+4<=4*C+9 -> strongPrice p tok ->
 carriesR d2 [] (rowTwoState ka tok) [] (amt 4).
Definition birthLaw : Prop := forall G:N,
 let rs:=[amt 4;(4*amt 4-3*amt 3)%Z] in
 let x1:=amt 5 in let x2:=amt 6 in let x3:=amt 7 in let x4:=amt 8 in
 let rs1:=newL up x1 rs in let a:=lastPaid up x1 rs in
 let rs2:=removelast (newL up x2 rs1) in let b:=lastPaid up x2 rs1 in
 let rs3:=newL up x3 rs2 in let c:=lastPaid up x3 rs2 in
 let g:=lin3e271_full.train_cost up b c in let gf:=save up G a b in let d:=lastPaid up x4 rs3 in
 let rs4:=removelast (newL up x4 rs3) in let G4:=(Z.to_N (lin3e257_div.token up d g)-2)%N in
 let v:=lin3e525_tick.further up d g gf in
 lin3e288_reserve.rich up G -> lin3e525_tick.readyGap d9 (rs3,lin3e525_tick.sixGap up,Some g,Some gf) ->
 (lin3e227_upper.tollL (Pnx up)+9*p4 (S (Pnx up))<=Z.of_N G)%Z ->
 Rise up x4 [lin3e34_tr.lvOf up (rs3,lin3e525_tick.sixGap up,Some g,Some gf)]
   [lin3e34_tr.lvOf up (rs4,G4,None,None);lin3e299_loose.loose (Pnx up) v] /\
 lin3e525_tick.readyGap d9 (rs4,G4,None,None) /\ lin3e288_reserve.rich up G4 /\
 @ladder true ka 8 0 rs4 /\ length rs4=4 /\
 (Z.of_N G-9*p4 (S (Pnx up))<=v<=Z.of_N G+4*lin3e40_l3.M3K ka)%Z.
End Link.
Import lin3e532_budget lin3h09_side lin3h12_route lin3e230_fire lin3h15_e505_step lin3e233_train lin3e242_limit lin3e226_space lin3e20_zone
 lin3h15_e504_hist lin3h16_e512_turn lin3h17_e512_turn lin3h20_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h11_token.tokT lin3h11_token.gapT.
Section Link.
Variable n:nat.
Local Notation ka := (level n).
Variables kc jc kk:nat.
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation xf := (fun u:nat=>@lin3h22_values.amountAt true (level n) u).
Definition rectLaw (U Kk:nat) : Prop := lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) xf U Kk.
End Link.
Import Znumtheory Zpow_facts lin3e38_up lin3r_rules lin3e35_kap lin3e227_start lin3h05_origin lin3h12_route lin3e582_path lin3e512_turn lin3h17_limit
 lin3e233_mark lin3e41_tow lin3e281_clear lin3e279_rows lin3h09_down lin3h11_token lin3h13_zone lin3h13_start lin3h14_open lin3e521_scale lin3e306_gap
 lin3e240_guard lin3e242_fall lin3e306_contact lin3e520_gaps lin3h12_join lin3e508_dist lin3e20_zone lin3h16_e512_turn lin3h17_e512_turn
 lin3h17_e546_cut lin3h17_e546_gate lin3e213_train lin3e42_fast lin3h41_mass lin3e570_row lin3e570_slots lin3e570_chain lin3e570_block lin3h46_bridge
 lin3h16_exact lin3h16_open lin3h17_eleven lin3h17_prefix lin3h18_twelve lin3h18_touch lin3h13_price lin3h22_cycle lin3h22_blank lin3h24_blank
 lin3h24_exit lin3h30_exit lin3h30_restart lin3h30_seg lin3e137_cnt lin3e92_crossz lin3h18_room lin3i25_sizes lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation irrFar := lin3h09_side.irrFar.
Lemma link_room o n Q : 9<=level n -> Q<=48 -> roomAtO o n Q.
Proof.
 intros K HQ. apply lin3h18_room.exact_roomO.
 - lia.
 - rewrite lin3e92_crossz.pK_l. pose proof (lin3e35_kap.lK_4 (level n) ltac:(lia)) as L4.
   pose proof (lin3ex6_far.far_big (level n) ltac:(lia)) as P. rewrite <-L4 in P.
   revert P. generalize (lK (level n)). intros l P. lia.
 - destruct (lin3e137_cnt.kL_form (S n)) as (q & r & Hq & Em & Hr & Ek). unfold level in K.
   destruct (Nat.even (S n));lia.
Qed.
Local Opaque tokT gapT rest4 credit4.
Section Link.
Variable n:nat.
Local Notation birthLaw := (lin3i28_link.birthLaw n).
Local Notation ka := (level n).
Local Notation e := (lin3e226_space.exitSize n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation E := (lin3e226_space.exitSize n+third (level n)+3).
Local Notation E2 := (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)).
Local Notation d0 := (@lin3h16_e526_test.descriptor true (level n)).
Hypothesis K : 9<=ka.
Lemma link_wide Q : Q<=48 -> roomAtO true n Q.
Proof. intro H. exact (link_room true n Q K H). Qed.
Theorem link_eleven FbN tail (y f res:nat) (mid:Q*tape) :
 lin3ex6u_c_x06_base.openLevel ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z -> creditAt res e f -> E+2<=res ->
 irrFar n FbN true e f tail 0 (zStart ka y) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  strongPrice (S (e+third ka)) (exitTok ka y d0 e) /\
  irrFar n FbN false E (exitGap ka y d0 e f) tail 11 (elevenZone ka (exitTok ka y d0 e)) dst /\
  (Z.of_nat f-24*p4 E<=Z.of_nat (exitGap ka y d0 e f))%Z /\ exitGap ka y d0 e f<=f.
Proof.
 intros Op Y Cr Fit Far.
 pose proof (lin3h16_stop.origin_stops n y K Y) as St.
 pose proof (lin3x06_base.stop_three n y f d0 St) as T4.
 assert (Res:(38*p4 E<=Z.of_nat f)%Z) by (apply (credit_reserve res e E f);[lia|exact Fit|exact Cr]).
 destruct St as [Hd Stp].
 pose proof (open_scales n) as Sc.
 assert (J:child_size [d0]=third ka) by (cbn [child_size];rewrite Hd;reflexivity).
 assert (E2':12<=e) by (unfold scales3 in Sc;lia).
 pose proof (quad_pos E) as PE. pose proof (quad_le e E ltac:(lia)) as LE.
 destruct (lin3h16_open.open_rises ka y ltac:(lia) (entry_funds n y (proj1 Y))) as [B3 _].
 destruct (lin3ex6u_c_x06_base.rises_open n FbN tail true e f _ _ mid Op (link_wide 2 ltac:(lia)) B3
   ltac:(clear - PE LE Res;lia) Far) as (c3 & Run3 & Far3).
 assert (Far3':irrFar n FbN true (S (S (e-2))) f tail 3 (zoneT [d0] [exitRow ka y] []) c3).
 { replace (S (S (e-2))) with e by (clear - E2';lia). cbn [zoneT]. rewrite Hd. exact Far3. }
 assert (F0:3+z3 (child_size [d0]) (e-2)=E) by (rewrite J;unfold z3;clear - E2';lia).
 assert (High:(16*p4 (3+z3 (child_size [d0]) (e-2))<=Z.of_nat f)%Z) by (rewrite F0;clear - PE Res;lia).
 assert (Paid:paidG (e-2)<=f).
 { pose proof (paidG_eq (e-2)) as Pd. pose proof (quad_le (e-2) E ltac:(lia)) as Mo. clear - Pd Mo PE Res. lia. }
 assert (SP:strongPrice (S (e+third ka)) (exitTok ka y d0 e)).
 { destruct (exit_priced n FbN 3 d0 [] (exitRow ka y) [] c3 (e-2) f tail Hd
     ltac:(rewrite J;exact Sc) Paid High ltac:(pose proof I;(clear;lia)) (link_wide 3 ltac:(clear;lia))
     (previous_short _ _ _ _ _ Stp) Far3') as [SP _].
   unfold exitTok.
   rewrite J in SP. replace (z3 (third ka) (e-2)) with (e+third ka) in SP by (unfold z3;clear - E2';lia).
   exact SP. }
 pose proof (token_loaded ka e _ ltac:(clear - E2';lia) SP) as L.
 pose proof (bills_testsF ka 7 4 _ _ false E (exitGap ka y d0 e f) (lin3ex6u_c_x06_w_h17_prefix.origin_prefix ka _ K L)) as T7.
 rewrite (exit_line ka y d0 e ltac:(lia) Hd) in T4.
 fold (exitTok ka y d0 e) in T4.
 pose proof (tests_app _ _ 1 7 3 _ _ _ _ _ _ _ _ _ _ _ _ T4 T7) as T.
 destruct (scheduleY n FbN tail 8 3 true e f _ false E _ _ c3
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res Far3) as (dst & Run2 & Far2 & Inv & Le2).
 exists dst.
 split;[exact (evstep_trans _ _ _ _ Run3 Run2)|]. split;[exact SP|]. split;[exact Far2|]. split;[exact Inv|exact Le2].
Qed.
Theorem link_twelve FbN tail (y f res:nat) (mid:Q*tape) :
 creditAt res e f ->
 strongPrice (S (e+third ka)) (exitTok ka y d0 e) ->
 irrFar n FbN false E (exitGap ka y d0 e f) tail 11 (elevenZone ka (exitTok ka y d0 e)) mid ->
 (Z.of_nat f-24*p4 E<=Z.of_nat (exitGap ka y d0 e f))%Z -> exitGap ka y d0 e f<=f ->
 E2+3<=res ->
 exists (g12 tok:nat) (dst:Q*tape), mid -[tm]->* dst /\
  strongPrice (S (E-1+PEof C)) tok /\
  irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) dst /\
  (Z.of_nat f-24*p4 E-24*p4 E2<=Z.of_nat g12)%Z /\ g12<=f.
Proof.
 intros Cr SP Far Lo Hi Fit.
 pose proof (lin3h20_adm.top_adm ka K) as Adm.
 assert (EE:E2=E+PEof C+1) by (unfold finalSize;lia).
 set (tok0:=exitTok ka y d0 e) in *. set (g11:=exitGap ka y d0 e f) in *.
 pose proof (open_scales n) as Sc3.
 assert (E2':12<=e) by (unfold scales3 in Sc3;lia).
 pose proof (sizes_gap n) as SG.
 assert (TC:third ka=S C) by reflexivity.
 pose proof (token_loaded ka e _ ltac:(lia) SP) as L.
 pose proof (lin3h18_twelve.prefix_ordinary ka tok0 K L) as O.
 pose proof (@lin3h18_call.refund_rich true ka 2 ltac:(lia) (origin_small ka 7 ltac:(lia) ltac:(lia))) as Ri.
 set (v:=@lin3h17_e513_gap.rest true ka 2 tok0) in *.
 assert (Sh:lin3e306_gap.short_gap C v).
 { destruct (@lin3h18_call.short_rest true ka 2 (S (e+third ka)) tok0 ltac:(clear - K;lia) (origin_small ka 7 ltac:(clear - K;lia) ltac:(clear;lia))
     ltac:(unfold spacing,PEof;(clear - E2' SG TC;lia)) ltac:(clear - E2' TC;lia) SP) as [A B].
   fold v in A,B. split;[exact A|]. clear - A B. lia. }
 assert (Sc:scales4 (PEof C) (E-1)) by (unfold scales4,PEof;lia).
 destruct (lin3ex6u_c_x06_w_h18_touch.call_touch ka 4 (@refund true ka 2) (d3K ka 0 0 0) v (E-1) g11 ltac:(lia)
   (origin_small ka 11 ltac:(lia) ltac:(lia)) Ri O eq_refl Adm Sh Sc) as (dd & Hd0 & De & Te).
 cbv zeta in Te.
 set (x:=callAmount ka 4 (@refund true ka 2)) in *.
 set (g12:=Z.to_nat (rest4 (PEof C) (E-1) (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) g11)) in *.
 set (tok:=Z.to_nat (credit4 (PEof C) (E-1) (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) (contact_mass C x (lin3e306_descend.left_gap C v)))) in *.
 replace (S (E-1)) with E in Te by lia.
 pose proof (quad_pos E) as PE. pose proof (quad_pos E2) as PE2.
 pose proof (quad_le E E2 ltac:(lia)) as LE.
 assert (Res:(38*p4 (S E2)<=Z.of_nat f)%Z) by (apply (credit_reserve res e (S E2) f);[lia|lia|exact Cr]).
 rewrite fourS in Res.
 assert (Room:roomAtO true n 11) by (apply link_wide;lia).
 destruct (scheduleY n FbN tail 1 11 false E g11 (elevenZone ka tok0) true E2 g12 (twelveZone ka tok) mid
   ltac:(pose proof I;lia) ltac:(intros _;exact Room)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ (tests_snoc (upperP ka) (fun J=>lineT ka J) 0 11 _ _ _ _ _ _ _ _ _ _ _ _
      (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) Te))
   ltac:(clear - PE PE2 LE Res Lo;lia) Far) as (dst & Run2 & Far2 & Inv & Le2).
 assert (Pr:strongPrice (S (E-1+PEof C)) tok).
 { refine (frozen_priced n FbN g11 tail 11 [dd] _ C x v mid (E-1)
     ltac:(pose proof I;lia) Room Sc _ De _).
   - clear - PE PE2 LE Res Lo. lia.
   - replace (S (E-1)) with E by lia. cbn [zoneT]. rewrite Hd0. exact Far. }
 exists g12,tok,dst.
 split;[exact Run2|].
 split;[exact Pr|]. split;[exact Far2|].
 split;[clear - PE PE2 LE Inv Lo;lia|clear - Le2 Hi;lia].
Qed.
Theorem link_three FbN tail (g12 tok:nat) (mid:Q*tape) (z1 z2 z3:list lev) :
 irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) mid ->
 (38*p4 E2<=Z.of_nat g12)%Z ->
 Rise C (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise C (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise C (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN true E2 g12 tail 27 (rowAt ka 12 z3) dst.
Proof.
 intros Far Res R1 R2 R3.
 pose proof (lin3h20_cycle.twentyseven_tests ka tok z1 z2 z3 true E2 g12 K R1 R2 R3) as U3.
 destruct (scheduleY n FbN tail 15 12 true E2 g12 _ true E2 g12 _ mid
   ltac:(pose proof I;(clear;lia)) ltac:(intros _;apply link_wide;(clear;lia))
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ U3) Res Far) as (dst & Run & Far2 & _).
 exists dst. split;[exact Run|exact Far2].
Qed.
Variables kc jc kk:nat.
Local Notation carryLaw := (lin3i28_link.carryLaw n kc jc kk).
Local Notation rectLaw := (lin3i28_link.rectLaw n kc jc kk).
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation E3 := (3+lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2)).
Local Notation rowAt := lin3h20_cycle.rowAt.
Local Notation carriesR := lin3h24_row.carries.
Local Notation rootD h := (lin3e255_tick.root (level n) h h 3).
Local Notation frame27 := (@frame true (level n) 27 (@lin3h16_e512_turn.lastRow true (level n) 12 (@lin3h17_e512_turn.refund true (level n) 10))).
Local Notation due27 := (@lin3h15_e504_hist.due true (level n) 27).
Lemma link_zone h tok :
 rowAt ka 12 [lin3e34_tr.lvOf C (rowTwoState ka tok)]=zoneT [rootD h; d2] [frame27; rowTwoState ka tok] [].
Proof. reflexivity. Qed.
Lemma link_child h : child_size [rootD h; d2]=S (Pnx C).
Proof. reflexivity. Qed.
Lemma link_exit Fb tail h tok p b c :
 let s1:=3+lin3e233_train.z3 (S (Pnx C)) p in
 let ds:=[rootD h; d2] in let rows:=[frame27; rowTwoState ka tok] in
 carriesR (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 lin3e233_mark.scales3 (S (Pnx C)) p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail 27 (rowAt ka 12 [lin3e34_tr.lvOf C (rowTwoState ka tok)]) c ->
 exists dst, c -[tm]->* dst /\
  irrFar n Fb false s1 (gapT ds rows due27 p b) tail 28
    (zoneT ds (cleared ds rows due27 (Z.to_N (tokT ds rows due27 p))) []) dst /\
  gapT ds rows due27 p b<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat (gapT ds rows due27 p b))%Z /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) p)) (Z.to_nat (tokT ds rows due27 p)).
Proof.
 intros s1 ds rows Ca Sc Pay Far.
 rewrite (link_zone h tok) in Far.
 unfold ds,rows in *. rewrite (lin3h30_exit.due_form ka 27) in *.
 pose proof (exit_far n Fb tail 27 (rootD h) [d2] frame27 [rowTwoState ka tok] p b c) as X.
 cbv zeta in X. rewrite (link_child h) in X.
 exact (X ltac:(clear;lia) (link_wide 27 ltac:(clear;lia)) eq_refl Ca Sc Pay Far).
Qed.
Lemma link_shape h tok t :
 let ds:=[rootD h; d2] in let rows:=[frame27; rowTwoState ka tok] in
 carriesR (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 zoneT ds (cleared ds rows due27 t) [] =
 @lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) [lin3e34_tr.lvOf C (rowTwoAfter ka t)].
Proof.
 intros ds rows Ca. unfold ds,rows. cbn [zoneT cleared].
 destruct (exit_root ka 12 27 14 _ h _ _ [lin3e34_tr.lvOf C (rowTwoAfter ka t)] eq_refl eq_refl ltac:(lia) Ca) as [T Eq].
 rewrite T. rewrite <-Eq. f_equal. f_equal.
 change (dP d2) with C. f_equal.
 change (callAmount ka 12 (@lin3h17_e512_turn.refund true ka 10)) with (callAmount ka (2*S 4+2) (@lin3h17_e512_turn.refund true ka (2*4+2))).
 rewrite (amount_call_at ka 4).
 unfold lin3e281_clear.empty_row,rowTwoState,rowTwoAfter. cbv zeta. unfold lin3e38_up.rsOf. cbn [fst].
 rewrite lin3h30_restart.newL_two. cbn [removelast]. reflexivity.
Qed.
Lemma link_exit_line Fb tail h tok p b c :
 let s1:=3+lin3e233_train.z3 (S (Pnx C)) p in
 carriesR (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 lin3e233_mark.scales3 (S (Pnx C)) p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail 27 (rowAt ka 12 [lin3e34_tr.lvOf C (rowTwoState ka tok)]) c ->
 exists dst (g' tk:nat), c -[tm]->* dst /\
  irrFar n Fb false s1 g' tail 28
    (@lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tk))]) dst /\
  g'<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat g')%Z /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) p)) tk.
Proof.
 intros s1 Ca Sc Pay Far.
 destruct (link_exit Fb tail h tok p b c Ca Sc Pay Far) as (dst & Run & Far2 & G1 & G2 & Pr2).
 rewrite (link_shape h tok _ Ca) in Far2.
 rewrite <-(Z_nat_N (tokT _ _ _ _)) in Far2.
 eexists dst,_,_. split;[exact Run|]. split;[exact Far2|]. split;[exact G1|]. split;[exact G2|exact Pr2].
Qed.
Theorem link_restart FbN tail (a:bool) (s g D Qd D0 v:nat) (mid:Q*tape) (z:list lev) :
 Qd=2*D -> D0=D-2 -> D=2*v -> 3<=D -> 2*D+3<=48 ->
 (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail Qd (@lin3h15_e505_step.line true ka Qd (startRow D (@lin3h17_e512_turn.refund true ka D0)) z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail (2*D+3) (rowAt ka D z) dst /\
  @lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2)).
Proof.
 intros -> -> Ev D3 Room Res Far.
 pose proof (lin3h17_limit.origin_small ka (2*D+3) ltac:(lia) ltac:(lia)) as L.
 assert (M4:(2*D) mod 4=0) by (subst D;replace (2*(2*v)) with (v*4) by lia;apply Nat.Div0.mod_mul).
 assert (M2:(2*D+1)/2=D) by (replace (2*D+1) with (1+D*2) by lia;rewrite Nat.div_add by lia;reflexivity).

 assert (L0:@lin3h17_e546_gate.rootLimit true ka (2*(D-2)+3))
   by exact (@lin3h17_e546_cut.prior_limit true ka (2*(D-2)+3) (2*D+3) ltac:(lia) ltac:(lia) L).
 pose proof (@lin3h18_call.refund_rich true ka (D-2) ltac:(lia) L0) as Ri.
 destruct (@lin3h20_cycle.start_three true ka D _ z ltac:(lia) L ltac:(split;[change (0=(2*D) mod 4);lia|change (D=2-2+(2*D+1)/2);lia]) Ri) as (B & Y).
 pose proof (bills_testsF ka 3 (2*D) _ _ a s g B) as T.
 destruct (scheduleY n FbN tail 3 (2*D) a s g _ a s g _ mid
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res Far) as (dst & Run & Far2 & _).
 exists dst. split;[exact Run|]. split;[|exact Y].
 unfold lin3h20_cycle.rowAt. exact Far2.
Qed.
Local Notation readyK D := (@lin3h18_cycle.rowReady true (level n) D (@lin3h17_e512_turn.refund true (level n) (D-2))).
Local Notation amt u := (@lin3h22_values.amountAt true (level n) u).
Local Notation up := (lin3e514_deficit.upstairs (level n)).
Local Notation d9 := (lin3e41_fin.d3K (level n) 0 0 0).
Theorem link_cycle FbN tail (a:bool) (s g D:nat) (mid:Q*tape) (z z':list lev) :
 2<=D -> 2*D+7<=48 ->
 readyK D -> (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail (2*D+3) (rowAt ka D z) mid ->
 Rise C (callAmount ka D (@lin3h17_e512_turn.refund true ka (D-2))) z z' ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail (2*(D+2)+3) (rowAt ka (D+2) z') dst /\
  readyK (D+2).
Proof.
 intros D2 Room Y Res Far R.
 pose proof (lin3h17_limit.origin_small ka (2*D+7) ltac:(lia) ltac:(lia)) as L.

 rewrite call_amount in R.
 destruct (@lin3h18_cycle.cycle_rise true ka D _ _ z' ltac:(lia) L Y R) as (B & Y').
 pose proof (bills_testsF ka 4 (2*D+3) _ _ a s g B) as T.
 destruct (scheduleY n FbN tail 4 (2*D+3) a s g _ a s g _ mid
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res Far) as (dst & Run & Far2 & _).
 exists dst. split;[exact Run|].
 replace (D+2-2) with D by lia. split;[|exact Y'].
 unfold lin3h20_cycle.rowAt. replace (D+2-2) with D by lia.
 replace (2*(D+2)+3) with (2*D+7) by lia. replace (2*D+3+4) with (2*D+7) in Far2 by lia. exact Far2.
Qed.
Theorem link_cycles FbN tail (a:bool) (s g:nat) (q:nat) : forall (zs:nat->list lev) (D:nat) (mid:Q*tape),
 2<=D -> 2*(D+2*q)+3<=48 ->
 readyK D -> (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail (2*D+3) (rowAt ka D (zs 0)) mid ->
 (forall i, i<q -> Rise C
    (callAmount ka (D+2*i) (@lin3h17_e512_turn.refund true ka (D+2*i-2))) (zs i) (zs (S i))) ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail (2*(D+2*q)+3) (rowAt ka (D+2*q) (zs q)) dst /\
  readyK (D+2*q).
Proof.
 induction q as [|q IH];intros zs D mid D2 Room Y Res Far Rs.
 - exists mid. replace (D+2*0) with D by lia. split;[constructor|]. exact (conj Far Y).
 - pose proof (Rs 0 ltac:(lia)) as R0. replace (D+2*0) with D in R0 by lia.
   destruct (link_cycle FbN tail a s g D mid (zs 0) (zs 1) D2 ltac:(lia) Y Res Far R0)
     as (c1 & Run1 & Far1 & Y1).
   destruct (IH (fun i=>zs (S i)) (D+2) c1 ltac:(lia) ltac:(lia) Y1 Res Far1) as (dst & Run2 & Far2 & Y2).
   { intros i Hi. pose proof (Rs (S i) ltac:(lia)) as R. replace (D+2*S i) with (D+2+2*i) in R by lia. exact R. }
   exists dst. replace (D+2*S q) with (D+2+2*q) by lia.
   split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. exact (conj Far2 Y2).
Qed.
Theorem link_quarter FbN tail (a:bool) (s g u:nat) rs G t (mid:Q*tape) :
 let x1:=amt (S u) in let x2:=amt (S (S u)) in let x3:=amt (S (S (S u))) in
 let rs1:=newL up x1 rs in let pa:=lastPaid up x1 rs in
 let rs2:=removelast (newL up x2 rs1) in let pb:=lastPaid up x2 rs1 in
 let rs3:=newL up x3 rs2 in let pc:=lastPaid up x3 rs2 in
 let row3:=(rs3,lin3e525_tick.sixGap up,Some (lin3e271_full.train_cost up pb pc),Some (save up G pa pb)) in
 @ladder true ka u 0 rs -> 3*length rs<=2*u+3 -> 2*(2*u+6+2*3)+3<=48 -> 4*(u+length rs+4)+24<=811 ->
 lin3e525_tick.readyGap d9 (rs,G,None,None) ->
 readyK (2*u+6) -> (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail (2*(2*u+6)+3) (rowAt ka (2*u+6) (lin3e34_tr.lvOf up (rs,G,None,None)::t)) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN a s g tail (2*(2*u+6+2*3)+3) (rowAt ka (2*u+6+2*3) (lin3e34_tr.lvOf up row3::t)) dst /\
  readyK (2*u+6+2*3) /\
  lin3e525_tick.readyGap d9 row3 /\ @ladder true ka (S (S (S u))) 0 rs3 /\ length rs3=S (S (length rs)).
Proof.
 intros x1 x2 x3 rs1 pa rs2 pb rs3 pc row3 L Hn Room HU G0 Y Res Far.
 pose proof (lin3h17_limit.origin_small ka (4*(u+length rs+4)+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 destruct (@lin3ex6u_c_h30_ladder.quarter_states true ka (u+length rs+4) u rs G t ltac:(lia) H Hd L Hn ltac:(lia) G0)
   as (z1 & z2 & R1 & R2 & R3 & G3 & L3 & N3).
 fold x1 x2 x3 in R1,R2,R3,G3,L3,N3. fold rs1 pa in R2,R3,G3,L3,N3. fold rs2 pb in R3,G3,L3,N3. fold rs3 pc in R3,G3,L3,N3.
 fold row3 in R3,G3.
 unfold x1 in R1. unfold x2 in R2. unfold x3 in R3.
 rewrite <-(amount_call_at ka (S u)) in R1. rewrite <-(amount_call_at ka (S (S u))) in R2.
 rewrite <-(amount_call_at ka (S (S (S u)))) in R3.
 set (z0:=lin3e34_tr.lvOf up (rs,G,None,None)::t) in *. set (z3':=lin3e34_tr.lvOf up row3::t) in *.
 destruct (link_cycles FbN tail a s g 3 (fun i=>match i with 0=>z0 | 1=>z1 | 2=>z2 | _=>z3' end) (2*u+6) mid
   ltac:(lia) ltac:(lia) Y Res Far) as (dst & Run & Far2 & Y2).
 - intros i Hi. destruct i as [|[|[|i]]];[| | |lia].
   + replace (2*u+6+2*0) with (2*S (S u)+2) by lia. replace (2*S (S u)+2-2) with (2*S u+2) by lia. exact R1.
   + replace (2*u+6+2*1) with (2*S (S (S u))+2) by lia. replace (2*S (S (S u))+2-2) with (2*S (S u)+2) by lia. exact R2.
   + replace (2*u+6+2*2) with (2*S (S (S (S u)))+2) by lia. replace (2*S (S (S (S u)))+2-2) with (2*S (S (S u))+2) by lia. exact R3.
 - exists dst. split;[exact Run|]. split;[exact Far2|]. split;[exact Y2|]. split;[exact G3|]. split;[exact L3|exact N3].
Qed.
Theorem link_thirtyone FbN tail (f g12 tok res:nat) (mid:Q*tape) :
 carryLaw -> creditAt res e f -> E3+3<=res ->
 strongPrice (S (E-1+PEof C)) tok ->
 irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) mid ->
 (Z.of_nat f-24*p4 E-24*p4 E2<=Z.of_nat g12)%Z -> g12<=f ->
 exists (g28 tok2:nat) (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN false E3 g28 tail 31 (rowAt ka 14 [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))]) dst /\
  readyK 14 /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) (E2-2))) tok2 /\
  (38*p4 E3<=Z.of_nat g28)%Z /\ (Z.of_nat f-24*p4 E-24*p4 E2-16*p4 E3<=Z.of_nat g28)%Z /\ g28<=f.
Proof.
 intros Ca2 Cr Fit Pr Far Lo Hi.
 pose proof (sizes_gap n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (HP & HQ & Sc & EE & E3e & LE & LE3).
 change (e+S C+3) with E in HP,HQ,Sc,EE,E3e,LE,LE3.
 change (S (4*C+8)) with (S (Pnx C)) in Sc,E3e.
 pose proof (lin3h17_limit.origin_small ka 40 ltac:(lia) ltac:(lia)) as H40.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as D.
 destruct (@lin3ex6u_c_h24_two.three_states true ka _ ltac:(lia) H40 D (fresh_ready ka (S (E-1+PEof C)) tok ltac:(lia) ltac:(clear - HP;lia) Pr))
   as (z1 & z2 & R1 & R2 & R3 & _).
 cbv zeta in R3. rewrite (lin3h24_blank.two_state ka tok) in R3.
 destruct (amount_calls ka) as (A1 & A2 & A3). rewrite <-A1 in R1. rewrite <-A2 in R2. rewrite <-A3 in R3.
 change (lin3e514_deficit.upstairs ka) with C in R1,R2,R3.
 assert (Res:(38*p4 (S E3)<=Z.of_nat f)%Z) by (apply (lin3h12_join.credit_reserve res e (S E3) f);[lia|lia|exact Cr]).
 rewrite fourS in Res.
 pose proof (lin3e508_dist.quad_pos E) as PE. pose proof (lin3e508_dist.quad_le E E2 LE) as L1.
 pose proof (lin3e508_dist.quad_le E2 E3 ltac:(lia)) as L2.
 assert (G38:(38*p4 E2<=Z.of_nat g12)%Z) by (clear - PE L1 L2 Res Lo;lia).
 assert (Pay:(32*p4 E3<=Z.of_nat g12)%Z) by (clear - PE L1 L2 Res Lo;lia).
 destruct (link_three FbN tail g12 tok mid z1 z2 _ Far G38 R1 R2 R3) as (c27 & Run2 & Far2).
 pose proof (lin3h24_blank.ready_twelve ka tok z1 z2 _ K R1 R2 R3) as RR.
 destruct (lin3h24_blank.first_full ka K RR) as [h Fu].
 pose proof (Ca2 tok _ HP HQ Pr) as C2.
 pose proof (both_carry ka tok d2 h _ ltac:(lia) eq_refl Fu eq_refl C2) as Ca.
 revert Far2. rewrite EE at 1. intro Far2.
 destruct (link_exit_line FbN tail h tok (E2-2) g12 c27 Ca Sc Pay Far2) as (c28 & g28 & tok2 & Run3 & Far3 & G1 & G2 & Pr2).
 assert (G38':(38*p4 E3<=Z.of_nat g28)%Z) by (clear - PE L1 L2 Res Lo G2;lia).
 destruct (link_restart FbN tail false E3 g28 14 28 12 7 c28 _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) G38' Far3)
   as (c31 & Run4 & Far4 & Rd).
 exists g28,tok2,c31.
 split;[exact (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ Run2 Run3) Run4)|].
 split;[exact Far4|]. split;[exact Rd|].
 split;[exact Pr2|]. split;[exact G38'|]. split;[clear - Lo G2;lia|clear - G1 Hi;lia].
Qed.
Local Notation xf := (fun u:nat=>@lin3h22_values.amountAt true (level n) u).
Local Notation rs4 := [amt 4;(4*amt 4-3*amt 3)%Z].
Local Notation zE := (S (lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2))).
Theorem link_birth FbN tail (g28 tok2:nat) (mid:Q*tape) :
 let G:=(N.of_nat tok2-2)%N in
 birthLaw -> readyK 14 -> strongPrice zE tok2 -> (38*p4 E3<=Z.of_nat g28)%Z ->
 irrFar n FbN false E3 g28 tail 31 (rowAt ka 14 [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))]) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN false E3 g28 tail 47
   (rowAt ka 22 [lin3e34_tr.lvOf up (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None);
                 lin3e299_loose.loose (Pnx up) (cvR d2 xf 4 rs4 G)]) dst /\
  readyK 22 /\ lin3e525_tick.readyGap d9 (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None) /\
  @ladder true ka 8 0 (crsR d2 xf 4 rs4 G) /\ length (crsR d2 xf 4 rs4 G)=4.
Proof.
 intros G Bl Rd Pr G38 Far.
 pose proof (sizes_gap n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & _ & E3e & _ & _).
 change (e+S C+3) with E in E3e. change (S (4*C+8)) with (S (Pnx C)) in E3e.
 pose proof (after_ready ka zE tok2 ltac:(lia) ltac:(clear - E3e;lia) Pr) as G0.
 unfold rowTwoAfter in G0.
 change [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))] with [lin3e34_tr.lvOf up (rs4,G,None,None)] in Far.
 destruct (link_quarter FbN tail false E3 g28 4 rs4 G [] mid (lin3h30_seg.after_ladder ka ltac:(lia)) ltac:(cbn [length];lia)
   ltac:(lia) ltac:(cbn [length];lia) G0 Rd G38 Far) as (c43 & Run1 & Far1 & Rd1 & G3 & L3 & N3).
 destruct (lin3h31_seg.price_room ka zE tok2 K ltac:(change up with C;unfold Pnx in *;clear - E3e;lia) Pr) as (Ri & HG).
 destruct (Bl G Ri G3 HG) as (R & G4r & Ri4 & L4 & N4 & Bv).
 match type of R with Rise _ _ ?z0 ?z1 => destruct (link_cycle FbN tail false E3 g28 20 c43 z0 z1 ltac:(clear;lia) ltac:(clear;lia) Rd1 G38 Far1) as (dst & Run2 & Far2 & Rd2) end.
 - change (callAmount ka 20 (@lin3h17_e512_turn.refund true ka (20-2))) with (callAmount ka (2*S 8+2) (@lin3h17_e512_turn.refund true ka (2*8+2))).
   rewrite (amount_call_at ka 8). exact R.
 - exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|].
   split;[exact Far2|]. split;[exact Rd2|]. split;[exact G4r|]. split;[exact L4|exact N4].
Qed.
Lemma link_sizes : farX e C 1=E3 /\ rowP C 1=Pnx C.
Proof.
 split;[|reflexivity].
 pose proof (open_scales n) as Sc. assert (E2':12<=e) by (unfold scales3 in Sc;lia). clear Sc. revert E2'.
 unfold farX,farE,exitOf,touchOf,rowP,lin3e242_limit.finalSize,lin3e233_train.z3,PEof,Pnx. change (third ka) with (S C). unfold Pnx. generalize e. intros e0 H. lia.
Qed.
Theorem link_grown (dsc:nat->ldat) FbN tail (g28 tok2 U Kk:nat) (dst:Q*tape) :
 let G:=(N.of_nat tok2-2)%N in
 rectLaw U Kk -> 9<=U -> 4<=Kk -> strongPrice zE tok2 ->
 irrFar n FbN false E3 g28 tail 47
   (rowAt ka 22 [lin3e34_tr.lvOf up (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None);
                 lin3e299_loose.loose (Pnx up) (cvR d2 xf 4 rs4 G)]) dst ->
 readyK 22 -> lin3e525_tick.readyGap d9 (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None) ->
 irrGrown n d2 dsc FbN tail 0 g28 dst.
Proof.
 intros G R HU HK Pr Far Rd G4r.
 pose proof (lin3h56_blank.sizes_gap20 n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & _ & E3e & _ & _).
 change (e+S C+3) with E in E3e. change (S (4*C+8)) with (S (Pnx C)) in E3e.
 destruct link_sizes as (EX & EP).
 assert (L5:rs4=rowList d2 (amt 0) 5).
 { apply (lin3ex6u_c_h50_bridge.ladder_ledger d2 _ xf U Kk R 4 rs4);[|reflexivity].
   exact (lin3h46_bridge.ladder_bridge ka 4 rs4 0 ltac:(cbn [length];lia) (lin3h30_seg.after_ladder ka ltac:(lia))). }
 destruct (lin3h52_entry.rect_closed d2 _ xf U Kk R 4 2 G eq_refl ltac:(lia)) as (_ & C1 & C2 & C4).
 rewrite <-L5 in C1,C2,C4.
 rewrite C1,C2,C4 in Far. rewrite C1,C2 in G4r.
 assert (RA:RegA (dP d2)) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (lin3ex6u_c_h50_bridge.rect_paid d2 _ xf U Kk R 0 ltac:(lia) ltac:(lia)) as P0.
 destruct (lin3h56_five.route_narrowD d2 (amt 0) zE tok2 RA
   ltac:(change (dP d2) with C;unfold lin3e521_scale.spacing,PEof,Pnx in *;unfold lin3e233_train.z3 in *;clear - E3e SG;lia)
   ltac:(change (dP d2) with C;unfold Pnx in *;unfold lin3e233_train.z3 in *;clear - E3e SG;lia) Pr P0) as (_ & NS).
 change (N.of_nat (tok2-2)) with (N.of_nat (tok2-2)) in NS.
 replace (N.of_nat (tok2-2)) with G in NS by (unfold G;lia).
 unfold lin3e525_tick.readyGap,lin3e34_tr.GI in G4r.
 assert (O:overRow d2 (amt 0) 0
   (lin3e34_tr.lvOf up (rowList d2 (amt 0) 9,lin3e570_slots.keptAt d2 (amt 0) 5,None,None)::
      [lin3e299_loose.loose (Pnx up) (lin3e570_slots.sentAt d2 (amt 0) 5 G)])
   [lin3e299_loose.loose (Pnx up) (lin3e570_slots.sentAt d2 (amt 0) 5 G)]).
 { unfold lin3e570_chain.overRow.
   rewrite <-(lin3e570_block.kept_gap d2 (amt 0) 0 (lin3h52_entry.rect_lam d2 _ xf U Kk R)).
   exact (lin3h52_entry.rect_slots d2 _ xf U Kk R 9 4 _ _ eq_refl ltac:(lia) ltac:(lia) G4r). }
 unfold irrGrown. cbv zeta.
 eexists _,_,_. split;[|split;[exact O|split;[|split;[|exact Rd]]]].
 - rewrite EX. exact Far.
 - rewrite EP. reflexivity.
 - rewrite EP. exact NS.
Qed.
End Link.
Theorem open_to_grown n kc jc kk k2 j2 q2 (dsc:nat->ldat) FbN tail (y f res U Kk:nat) (mid:Q*tape) :
 let ka:=level n in let e:=lin3e226_space.exitSize n in let C:=Pnx (upperP ka) in
 9<=ka -> lin3ex6u_c_x06_base.openLevel ka ->
 carryLaw n kc jc kk -> birthLaw n -> lin3i28_link.rectLaw n k2 j2 q2 U Kk -> 9<=U -> 4<=Kk ->
 (p4 e<=Z.of_nat y<=16*p4 e)%Z -> creditAt res e f -> farX e C 1+3<=res ->
 irrFar n FbN true e f tail 0 (zStart ka y) mid ->
 exists (g:nat) (dst:Q*tape), mid -[tm]->* dst /\
  irrGrown n (lin3e41_fin.d3K ka k2 j2 q2) dsc FbN tail 0 g dst /\ gapOK n f 0 g.
Proof.
 intros ka e C K Op Ca Bi Re HU HK Y Cr Fit Far.
 destruct (link_sizes n K) as (EX & _). fold ka e C in EX.
 pose proof (sizes_gap n) as SG. fold ka e in SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & EE & E3e & LE & LE3).
 change (S (4*C+8)) with (S (Pnx C)) in E3e.
 change (e+S C+3) with (e+third ka+3) in EE,E3e,LE,LE3.
 rewrite EX in Fit.
 destruct (link_eleven n K FbN tail y f res mid Op Y Cr ltac:(fold ka e C;clear - Fit E3e LE LE3;lia) Far)
   as (c11 & Run1 & SP & Far1 & Lo1 & Hi1).
 destruct (link_twelve n K FbN tail y f res c11 Cr SP Far1 Lo1 Hi1 ltac:(fold ka e C;clear - Fit E3e LE LE3;lia))
   as (g12 & tok & c12 & Run2 & Pr & Far2 & Lo2 & Hi2).
 destruct (link_thirtyone n K kc jc kk FbN tail f g12 tok res c12 Ca Cr Fit Pr Far2 Lo2 Hi2)
   as (g28 & tok2 & c31 & Run3 & Far3 & Rd & Pr2 & G38 & Lo3 & Hi3).
 destruct (link_birth n K k2 j2 q2 FbN tail g28 tok2 c31 Bi Rd Pr2 G38 Far3)
   as (dst & Run4 & Far4 & Rd4 & G4r & _ & _).
 exists g28,dst.
 split;[exact (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 Run2) Run3) Run4)|].
 split;[exact (link_grown n K k2 j2 q2 dsc FbN tail g28 tok2 U Kk dst Re HU HK Pr2 Far4 Rd4 G4r)|].
 unfold gapOK. fold ka e C. rewrite EX. split;[|exact Hi3].
 pose proof (lin3e508_dist.quad_pos (e+third ka+3)) as PE.
 pose proof (lin3e508_dist.quad_le (S (e+third ka+3)) (finalSize (PEof C) (e+third ka+3-1)) ltac:(unfold finalSize;lia)) as L1.
 pose proof (lin3e508_dist.quad_le (S (finalSize (PEof C) (e+third ka+3-1)))
   (3+lin3e233_train.z3 (S (Pnx C)) (finalSize (PEof C) (e+third ka+3-1)-2)) ltac:(unfold lin3e233_train.z3;clear - EE;lia)) as L2.
 rewrite fourS in L1,L2. fold ka e C in Lo3. clear - PE L1 L2 Lo3. lia.
Qed.
End lin3i28_link.

Module lin3i31_laws.
Import Znumtheory Zpow_facts lin3e28_cert lin3e38_k2 lin3e221_loop lin3e93_sweep lin3e560_gap lin3h17_limit lin3e41_tow lin3e526_scan lin3e558_action
 lin3e288_class lin3e288_reserve lin3e229_hit lin3e42_fast lin3h22_four lin3h24_row lin3h24_nine lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e508_dist
 lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate
 lin3e525_tick lin3h22_values lin3h22_rises lin3h22_general lin3h31_full lin3h28_place lin3e297_interval lin3e297_threshold lin3e299_loose
 lin3e213_train lin3e227_upper lin3e257_div lin3h31_birth lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Opaque kapT lamT kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold lin3h24_two.ownOf lin3h24_two.keep save
 train_cost hitValue token bill lin3e230_cost.thirdGap tollL.
Theorem carries_at ka j tok p :
 let C:=upstairs ka in
 (9<=ka)%nat -> lin3x21_hit.hitCert ka 2 1 j ->
 (2*C+6<=p)%nat -> (p+4<=4*C+9)%nat -> strongPrice p tok ->
 carries (d3K ka j j 0) [] (rowTwoState ka tok) [] (@amountAt true ka 4).
Proof.
 intros C K Cert HP HQ [Lo Hi].
 pose proof (lin3h17_limit.origin_small ka 48 ltac:(lia) ltac:(lia)) as H48.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (PL:forall Q, (Q<=48)%nat -> @rootLimit true ka Q)
   by (intros Q HQ0;exact (@lin3h17_e546_cut.prior_limit true ka Q 48 ltac:(lia) HQ0 H48)).
 set (x1:=@amountAt true ka 1). set (x2:=@amountAt true ka 2). set (x3:=@amountAt true ka 3). set (x4:=@amountAt true ka 4).
 set (b:=4*x2-3*x1). set (c:=4*x3-3*x2). set (G:=N.of_nat (tok-2)).
 set (e:=d3K ka j j 0).
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat C) in MW.
 assert (L0:0<=lo3K ka) by (destruct D as (_ & _ & _ & X & _);exact X).
 assert (V:forall v, @lin3ex6u_c_h22_general.goodValue true ka 6 v -> lo3K ka<=v<=M3K ka)
   by (intros v Gv;exact (proj1 (@lin3ex6u_c_h22_general.value_tests_at true ka 6 v ltac:(lia) (PL (4*6+24)%nat ltac:(lia)) Hd Gv))).
 pose proof (V _ (@lin3ex6u_c_h22_general.amount_good true ka 6 1 ltac:(clear - Hd K;lia) ltac:(clear - Hd;lia) (PL (4*S (S 1)+3)%nat ltac:(clear - Hd;lia)))) as B1. fold x1 in B1.
 pose proof (V _ (@lin3h22_four.mixed_good true ka 6 1 ltac:(clear - Hd K;lia) ltac:(clear - Hd;lia) (PL (4*S (S (S 1))+3)%nat ltac:(clear - Hd;lia)))) as Bb. fold x1 x2 b in Bb.
 pose proof (V _ (@lin3h22_four.mixed_good true ka 6 2 ltac:(lia) ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia)))) as Bc. fold x2 x3 c in Bc.
 destruct (lin3h22_four.origin_fourth ka ltac:(clear - Hd K;lia)) as (Bu & El & Mt). fold x2 x3 x4 c in Bu,El,Mt.
 change (dP (d3K ka 0 0 0)) with C in El,Mt.
 set (d:=4*(4*x4-3*x3)-3*c) in *.
 assert (Bd:lo3K ka<=d<=M3K ka).
 { destruct Bu as (_ & _ & (_ & Fa)). change (dP (d3K ka 0 0 0)) with C in Fa. rewrite newL_two in Fa.
   inversion Fa as [|? ? _ Fb]. inversion Fb as [|? ? _ Fc]. inversion Fc as [|? ? Fd _]. exact (proj1 Fd). }
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 1 ltac:(lia) (PL (4*S (S (S 1))+3)%nat ltac:(lia))) as Mb. fold x1 x2 b in Mb.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 2 ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as Mc. fold x2 x3 c in Mc.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 3 ltac:(clear - Hd K;lia) (PL (4*S (S (S 3))+3)%nat ltac:(clear - Hd;lia))) as M34. fold x3 x4 in M34.
 pose proof (@lin3ex6u_c_h24_two.mass_sign true ka ltac:(clear - Hd K;lia) (PL 40%nat ltac:(clear - Hd;lia))) as Ms.
 assert (O:b<=d).
 { pose proof lam3_ge as Lg. pose proof (wt_quad 3) as Q3. pose proof (wt_pos 1). pose proof (wt_pos 2). pose proof (wt_pos 3).
   apply (Z.mul_le_mono_pos_l _ _ (lam3-1));[(clear - Hd Lg; lia)|].
   assert (Md:vL lam3 (kap3K ka) d=4*vL lam3 (kap3K ka) (4*x4-3*x3)-3*vL lam3 (kap3K ka) c) by (unfold d,vL;ring).
   rewrite M34,Mc in Md. unfold vL in Mb at 1. unfold vL in Md at 1.
   match type of Ms with 0<= ?f0 * ?m0 => revert Mb Md Ms;generalize m0;generalize f0 end. intros f m Mb Md Ms.
   assert (X:0<=(16*wt 4-24*wt 3+5*wt 2+3*wt 1)*(f*m)) by (apply Z.mul_nonneg_nonneg;[(clear - H H0 H1 Hd Q3; lia)|exact Ms]).
   replace ((lam3-1)*d) with ((lam3-1)*d+kap3K ka-kap3K ka) by ring. rewrite Md.
   replace ((lam3-1)*b) with ((lam3-1)*b+kap3K ka-kap3K ka) by ring. rewrite Mb.
   apply Z.le_0_sub. match goal with |- 0 <= ?e0 => replace e0 with ((16*wt 4-24*wt 3+5*wt 2+3*wt 1)*(f*m)) by ring end. exact X. }
 assert (P2:(2<=C)%nat) by (unfold C,upstairs,Pnx;lia).
 pose proof (hit_bounds C b c d P2 ltac:(clear - Bb Hd L0 b;lia) ltac:(clear - Bc Hd L0 c;lia) ltac:(clear - Bd C Hd MW O b d;lia) ltac:(clear - Bc C Hd MW c;lia) O ltac:(clear - Bd C Hd MW d;lia)) as Y0.
 assert (W:winC (2*S C+2) j j 0 (Z.to_N (hitY C b c d) mod 4^N.of_nat (S j))=true).
 { exact (lin3x21_row.hit_mixed ka 1 j b c d Cert Mb Mc Y0). }
 assert (Sc:scanned e x4 [x3;c]).
 { split;[exact Bu|]. split;[change (dP e) with C;change (dD0 e) with (dD0 (d3K ka 0 0 0));rewrite El;exact Mt|].
   change (dP e) with C. rewrite El. unfold e. rewrite (lin3h24_nine.outR_three ka j j 0 x4 (length [x3;c])). cbn [length]. symmetry.
   exact (@lin3ex6u_c_h24_two.out_two true ka ltac:(lia) (PL (4*S (S 4)+3)%nat ltac:(lia))). }
 assert (Ri:rich C G).
 { unfold rich,G. rewrite nat_N_Z.
   pose proof (quad_le (S (S (S (S (S (S (S (C+C)))))))) (S p) ltac:(lia)) as A.
   rewrite !fourS,quad_plus in A. pose proof (quad_pos C) as B.
   assert (X:1<=p4 C*p4 C) by (apply (Z.mul_le_mono_nonneg 1 _ 1);(clear - B C Hd;lia)).
   rewrite fourS in Lo. revert A X Lo. generalize (p4 C*p4 C). generalize (p4 p). clear. intros a q A X Lo. lia. }
 pose proof (second_full e G x1 b c x4 [x3;c] D R Sc Ri) as SF. cbv zeta in SF. change (dP e) with C in SF. rewrite El in SF.
 destruct (SF ltac:((clear - B1 Hd L0 x1; lia)) ltac:((clear - Bb Hd L0 b; lia)) ltac:((clear - Bd C Hd MW O b d; lia)) ltac:((clear - Bc Hd L0 c; lia)) ltac:((clear - Bc C Hd MW c; lia)) O ltac:((clear - Bd C Hd MW d; lia)) W) as (Fu & Sh).
 change (dP e) with C in Fu,Sh.
 unfold rowTwoState. fold C x1 x2 x3 b c G. cbn [carries]. split;[reflexivity|]. split;[exact Fu|].
 split;[unfold C,upstairs,Pnx;change (dP e) with (Pnx (upperP ka));unfold Pnx;(clear - Hd;lia)|].
 change (dP e) with C. rewrite El. apply (short_last C G x1 b _ _ R);[(clear - B1 Hd L0 x1;lia)|(clear - Bb Hd L0 b;lia)|(clear - Bd C Hd MW O b d;lia)|exact Sh|].
 unfold G. rewrite nat_N_Z.
 pose proof (quad_le (p+4) (S (Pnx C)) ltac:(unfold Pnx;(clear - C HQ Hd;lia))) as A. rewrite quad_plus in A. change (p4 4) with 256 in A.
 pose proof (quad_le C p ltac:(lia)) as A2. rewrite <-p4_eq in MW. pose proof (quad_pos C) as Qp.
 revert A A2 Hi MW Qp. destruct B1 as [_ B1]. revert B1. generalize (M3K ka),(p4 p),(p4 C),(p4 (S (Pnx C))). clear. intros. lia.
Qed.
Theorem ladder_fullJ ka j u rs G :
 let C:=upstairs ka in
 let x1:=am ka (S u) in let x2:=am ka (S (S u)) in let x3:=am ka (S (S (S u))) in let x4:=am ka (S (S (S (S u)))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 (9<=ka)%nat -> lin3x21_hit.hitCert ka (S (S u)) (S (length rs)) j -> lad ka u 0 rs -> (3*length rs<=2*u+2)%nat -> (4*(u+length rs+6)+24<=811)%nat ->
 rich C G ->
 fullRow (d3K ka j j 0) x4 rs3 (train_cost C b c) (save C G a b) /\
 4*hitValue C (lastPaid C x4 rs3) (Z.of_N (train_cost C b c))<=p4 (2*S C+2) /\
 0<=a<=M3K ka /\ 0<=b<=M3K ka /\ 0<=lastPaid C x4 rs3<=M3K ka /\
 lad ka (S (S (S (S u)))) 0 (newL C x4 rs3) /\ length rs3=S (S (length rs)).
Proof.
 intros C x1 x2 x3 x4 rs1 a rs2 b rs3 c K Cert L Hn0 HU Ri. assert (Hn:(length rs<=S u)%nat) by lia.
 set (U:=(u+length rs+6)%nat) in *. assert (EU:U=(u+length rs+6)%nat) by reflexivity.
 pose proof (lin3h17_limit.origin_small ka (4*U+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (K7:(7<=ka)%nat) by lia.
 assert (PL:forall Q, (Q<=811)%nat -> @rootLimit true ka Q) by (intros Q HQ;exact (lin3h17_limit.origin_small ka Q ltac:(lia) HQ)).
 assert (A1:mass ka (wt (S u)) x1) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S u) ltac:(lia) (PL (4*S (S (S u))+3)%nat ltac:(lia))).
 assert (A2:mass ka (wt (S (S u))) x2) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S (S u)) ltac:(lia) (PL (4*S (S (S (S u)))+3)%nat ltac:(lia))).
 assert (A3:mass ka (wt (S (S (S u)))) x3) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S (S (S u))) ltac:(lia) (PL (4*S (S (S (S (S u))))+3)%nat ltac:(lia))).
 assert (A4:mass ka (wt (S (S (S (S u))))) x4) by exact (@lin3ex6u_c_h22_values.amount_value true ka (S (S (S (S u)))) ltac:(lia) (PL (4*S (S (S (S (S (S u)))))+3)%nat ltac:(lia))).
 assert (L1:lad ka (S u) 0 rs1) by exact (@ladder_new true ka u C x1 rs Hn A1 L).
 assert (N1:length rs1=S (length rs)) by apply newL_length.
 assert (L2':lad ka (S (S u)) 0 (newL C x2 rs1)) by (apply ladder_new;[lia|exact A2|exact L1]).
 assert (N2':length (newL C x2 rs1)=S (S (length rs))) by (rewrite newL_length,N1;reflexivity).
 assert (L2:lad ka (S (S u)) 0 rs2) by exact (@ladder_cut true _ _ _ _ L2').
 assert (N2:length rs2=S (length rs)) by (unfold rs2;rewrite cut_length,N2';lia).
 assert (L3:lad ka (S (S (S u))) 0 rs3) by (apply ladder_new;[lia|exact A3|exact L2]).
 assert (N3:length rs3=S (S (length rs))) by (unfold rs3;rewrite newL_length,N2;reflexivity).
 assert (L4:lad ka (S (S (S (S u)))) 0 (newL C x4 rs3)) by (apply ladder_new;[lia|exact A4|exact L3]).
 assert (N4:length (newL C x4 rs3)=S (S (S (length rs)))) by (rewrite newL_length,N3;reflexivity).
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ rs1 0 L1 ltac:(lia) ltac:(lia)) as F1.
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ _ 0 L2' ltac:(lia) ltac:(lia)) as F2'.
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ rs3 0 L3 ltac:(lia) ltac:(lia)) as F3.
 pose proof (@lin3ex6u_c_h30_ladder.ladder_good true ka U _ _ 0 L4 ltac:(lia) ltac:(lia)) as F4.
 pose proof (fun v => @lin3ex6u_c_h22_general.value_tests_at true ka U v K7 H Hd) as V.
 set (d:=lastPaid C x4 rs3).
 pose proof (V _ (proj1 (Forall_forall _ _) F1 _ (newL_last C x1 rs))) as (Ba & _). fold a in Ba.
 pose proof (V _ (proj1 (Forall_forall _ _) F2' _ (newL_last C x2 rs1))) as (Bb & _). fold b in Bb.
 pose proof (V _ (proj1 (Forall_forall _ _) F3 _ (newL_last C x3 rs2))) as (Bc & _). fold c in Bc.
 pose proof (V _ (proj1 (Forall_forall _ _) F4 _ (newL_last C x4 rs3))) as (Bd & _ & Mt). fold d in Bd,Mt.
 pose proof (@paid_mass ka (S u) C x2 rs1 ltac:(lia) A2 L1) as Mb. fold b in Mb. rewrite N1 in Mb.
 pose proof (@paid_mass ka (S (S u)) C x3 rs2 ltac:(lia) A3 L2) as Mc. fold c in Mc. rewrite N2 in Mc.
 pose proof (@paid_mass ka (S (S (S u))) C x4 rs3 ltac:(lia) A4 L3) as Md. fold d in Md. rewrite N3 in Md.
 set (e:=d3K ka j j 0).
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat C) in MW.
 assert (L0:0<=lo3K ka) by (destruct D as (_ & _ & _ & X & _);exact X).
 assert (O:b<=d).
 { apply (lin3ex6u_c_h31_full.mass_le ka _ _ b d ltac:(clear - Hd K7;lia) (PL 40%nat ltac:(clear - Hd;lia)) Mb Md). apply coef_order;(clear - Hd Hn Hn0;lia). }
 assert (P2:(2<=C)%nat) by (unfold C,upstairs,Pnx;lia).
 pose proof (hit_bounds C b c d P2 ltac:((clear - Bb Hd L0 b; lia)) ltac:((clear - Bc Hd L0 c; lia)) ltac:((clear - Bb C Hd MW b; lia)) ltac:((clear - Bc C Hd MW c; lia)) O ltac:((clear - Bd C Hd MW d; lia))) as Y0.
 assert (W:winC (2*S C+2) j j 0 (Z.to_N (hitY C b c d) mod 4^N.of_nat (S j))=true).
 { exact (lin3x21_row.hit_coef ka (S (S u)) (S (length rs)) j b c d Cert ltac:(clear - Hn0;lia) Mb Mc Y0). }
 assert (Sc:scanned e x4 rs3).
 { split;[exact (@lin3ex6u_c_h30_ladder.good_budgeted true ka U x4 rs3 K7 H Hd F3 F4)|].
   split;[exact Mt|].
   change (dP e) with C. fold d. unfold e. rewrite (lin3h24_nine.outR_three ka j j 0 x4 (length rs3)). symmetry.
   apply (exit_alg lam3 (kap3K ka) x4 d (length rs3)
     (factor (upperP ka) lam2*(wt (S (S (S (S u)))-length rs3)*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0))) lam3_ge).
   - rewrite A4. replace (S (S (S (S u)))) with ((S (S (S (S u)))-length rs3)+length rs3)%nat at 1 by (clear - Hd Hn0 N3 rs3;lia).
     rewrite wt_add. apply alg_move.
   - rewrite Md. rewrite <-N3. unfold coefAt. apply alg_move. }
 pose proof (second_full e G a b c x4 rs3 D R Sc Ri) as SF. cbv zeta in SF. change (dP e) with C in SF. fold d in SF.
 destruct (SF ltac:((clear - Ba Hd L0 a; lia)) ltac:((clear - Bb Hd L0 b; lia)) ltac:((clear - Bb C Hd MW b; lia)) ltac:((clear - Bc Hd L0 c; lia)) ltac:((clear - Bc C Hd MW c; lia)) O ltac:((clear - Bd C Hd MW d; lia)) W) as (Fu & Sh).
 split;[exact Fu|]. split;[exact Sh|]. split;[(clear - Ba Hd L0 a;lia)|]. split;[(clear - Bb Hd L0 b;lia)|]. split;[(clear - Bd Hd L0 d;lia)|]. split;[exact L4|exact N3].
Qed.
Theorem birth_statesJ ka j u rs G :
 let C:=upstairs ka in
 let x1:=am ka (S u) in let x2:=am ka (S (S u)) in let x3:=am ka (S (S (S u))) in let x4:=am ka (S (S (S (S u)))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 let g:=train_cost C b c in let gf:=save C G a b in let d:=lastPaid C x4 rs3 in
 let rs4:=removelast (newL C x4 rs3) in let G4:=(Z.to_N (token C d g)-2)%N in let v:=further C d g gf in
 (9<=ka)%nat -> lin3x21_hit.hitCert ka (S (S u)) (S (length rs)) j -> lad ka u 0 rs -> (3*length rs<=2*u+2)%nat -> (4*(u+length rs+6)+24<=811)%nat ->
 rich C G -> readyGap (d3K ka 0 0 0) (rs3,sixGap C,Some g,Some gf) ->
 tollL (Pnx C)+9*p4 (S (Pnx C))<=Z.of_N G ->
 Rise C x4 [lvOf C (rs3,sixGap C,Some g,Some gf)] [lvOf C (rs4,G4,None,None);lin3e299_loose.loose (Pnx C) v] /\
 readyGap (d3K ka 0 0 0) (rs4,G4,None,None) /\ rich C G4 /\
 lad ka (S (S (S (S u)))) 0 rs4 /\ length rs4=S (S (length rs)) /\
 Z.of_N G-9*p4 (S (Pnx C))<=v<=Z.of_N G+4*M3K ka.
Proof.
 intros C x1 x2 x3 x4 rs1 a rs2 b rs3 c g gf d rs4 G4 v K Cert L Hn HU Ri Rd HG.
 destruct (ladder_fullJ ka j u rs G K Cert L Hn HU Ri) as (Fu & Sh & Ba & Bb & Bd & L4 & N3).
 fold C x1 x2 x3 x4 rs1 a rs2 b rs3 c in Fu,Sh,Ba,Bb,Bd,L4,N3. fold g gf in Fu,Sh. fold d in Sh,Bd.
 set (e:=d3K ka j j 0) in *.
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat C) in MW.
 destruct Fu as (Sc & G41 & En). destruct Sc as (Bu & Mt & _).
 change (dP e) with C in Mt,En. fold d in Mt,En.
 destruct En as (La & T0 & T2 & B0). change (dP e) with C in T0,T2,B0. change (dM e) with (M3K ka) in B0.
 assert (B4:4*b<=4^Z.of_nat C) by lia.
 pose proof (issue_limits e G a b d g R (proj1 Ba) (proj1 Bb) B4 (lands_landing _ _ _ La)) as I.
 cbv zeta in I. change (dP e) with C in I. fold gf in I. fold (further C d g gf) in I. fold v in I.
 split.
 - exact (birth_top e x4 rs3 g gf Bu Rd Mt (conj La (conj T0 (conj T2 B0))) ltac:(change (dP e) with C;fold d;fold v;(clear - C HG I T2 a d g v;lia))
     ltac:(change (dP e) with C;fold d;fold v;pose proof (costs_positive (Pnx C) (proj2 (proj2 R)));pose proof (four_pos (S (Pnx C)));(clear - C H HG I T2 a d g v;lia))).
 - split.
   { change (lin3e34_tr.B0of C (M3K ka)<=Z.of_N G4). unfold G4. lia. }
   split.
   { destruct La as (_ & La2 & _). exact (rich_return C d g R ltac:(lia) La2). }
   split;[exact (@ladder_cut true _ _ _ _ L4)|].
   split;[unfold rs4;rewrite cut_length,newL_length,N3;(clear - C T2 d g;lia)|(clear - Ba C I T2 a d g v;lia)].
Qed.
Theorem carry_law n : (9<=level n)%nat -> exists j, lin3i28_link.carryLaw n j j 0.
Proof.
 intro K. destruct (lin3x21_hit.hit_cert (level n) 2 1 ltac:(clear - K;lia) ltac:(clear;lia)) as [j Cert]. exists j. intros tok p HP HQ Pr.
 exact (carries_at (level n) j tok p K Cert HP HQ Pr).
Qed.
Theorem birth_law n : (9<=level n)%nat -> lin3i28_link.birthLaw n.
Proof.
 intros K G. destruct (lin3x21_hit.hit_cert (level n) 6 3 ltac:(clear - K;lia) ltac:(clear;lia)) as [j Cert]. cbv zeta. intros Ri Rd HG.
 refine (birth_statesJ (level n) j 4 _ G K _
   (lin3h30_seg.after_ladder (level n) ltac:(lia)) _ _ Ri Rd HG);[exact Cert|cbn [length];lia|cbn [length];lia].
Qed.
End lin3i31_laws.
