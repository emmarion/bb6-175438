(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e110_to_h08_path
 e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e267_to_e581_range e269_to_e581_low e26_to_e485_digits e270_to_e593_tail e27_to_e28_merge e27_to_e38_up
 e290_to_e549_weight e30_to_e40_chk e343_to_e695_law e35_to_e36_word e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge
 e424_to_e581_prices e437_to_e566_core e481_to_e597_fixed e491_to_e706_join e499_to_e512_hit e503_to_e537_digit e516_to_e715_compare
 e522_to_e566_weight e547_to_h17_limit e554_to_e596_variation e558_to_h89_step e570_to_e617_path e577_to_h36_gate e580_to_e581_gate
 e581_middle_to_words e585_to_e684_depth e610_to_h07_all e82_to_e90_run e83_to_e89_tokj e92_to_e509_factor e93_to_e612_life h20_to_h30_restart
 h32_to_x21_row m1_to_m2_reent.
From L3 Require lin3h41_ok.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e645_wide.
Import Individual62 lin3e267_class lin3e270_complete lin3e270_range lin3e35_kap lin3e38_lvl lin3e40_w3 lin3e40_x lin3e41_tow lin3e581_range
 lin3e584_row lin3e42_fast lin3e579_speed lin3e592_limit lin3e592_base lin3e579_class lin3e579_tower.
Local Open Scope nat_scope.
Lemma all_width k z :
 6<=k -> z<=k -> let j:=childH k (rowIndex z) in 2*S j<=PbK k /\ j<=PL k 2.
Proof.
 intros K Z0 j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
Theorem all_profiles k z :
 6<=k -> 2<=z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K [J Z0]. destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 split.
 - destruct z as [|z];[lia|]. unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
 - split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
   unfold profile. apply generated_class;lia.
Qed.
Lemma lock_width k z u v :
 k<lock z u -> u<=v ->
 S (childH k (rowIndex z))<=speed (S (rowIndex z))*(v-v/2)+2*speed (S (rowIndex z)).
Proof.
 intros K U. unfold lock in K. unfold childH,span.
 pose proof (speed_room z) as T.
 assert (A:u/2<=v-v/2) by (pose proof (Nat.Div0.mul_div_le u 2);pose proof (Nat.Div0.mul_div_le v 2);lia).
 pose proof (Nat.mul_le_mono_l _ _ (speed (S (rowIndex z))) A).
 rewrite Nat.mul_add_distr_l in K. unfold rowIndex in *. lia.
Qed.
End lin3e645_wide.

Module lin3ex6u_c_h42_rect.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e526_scan lin3e288_class lin3e288_reserve lin3h24_nine lin3h30_ladder lin3e257_exit
 lin3e271_full lin3e34_tr lin3e525_tick lin3h22_values lin3h22_general lin3h24_two lin3e257_div lin3h31_full lin3h32_line lin3e229_hit lin3h40_route
 lin3h40_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Theorem rect_place e W x U K u rs G bf t : lin3x17_row.rowRect e W x U K ->
 let P:=dP e in let x1:=x (S u) in
 ladderG e W u 0 rs -> (3*length rs<=2*u+4)%nat -> (S u<=U)%nat -> (length rs<=K)%nat ->
 readyGap e (rs,G,None,bf) ->
 Rise P x1 (lvOf P (rs,G,None,bf)::t) (lvOf P (newL P x1 rs,sixGap P,Some (hold P G (lastPaid P x1 rs)),bf)::t) /\
 readyGap e (newL P x1 rs,sixGap P,Some (hold P G (lastPaid P x1 rs)),bf) /\
 ladderG e W (S u) 0 (newL P x1 rs) /\ length (newL P x1 rs)=S (length rs) /\
 massG e W (cfL (dlam e) (S u) (length rs)) (lastPaid P x1 rs) /\ okG e (lastPaid P x1 rs).
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) P x1 L Hn0 HU HK G0. assert (Hn:(length rs<=S u)%nat) by lia.
 assert (A1:massG e W (dlam e^Z.of_nat (S u)) x1) by exact (Hin (S u) ltac:(lia)).
 assert (L1:ladderG e W (S u) 0 (newL P x1 rs)) by exact (ladder_newG e W H4 u P x1 rs Hn A1 L).
 assert (N1:length (newL P x1 rs)=S (length rs)) by apply newL_length.
 pose proof (lin3x17_row.ladder_okR e W U K Htest u rs 0 L ltac:(lia) ltac:(lia) ltac:(lia)) as F0.
 pose proof (lin3x17_row.ladder_okR e W U K Htest _ _ 0 L1 ltac:(lia) ltac:(lia) ltac:(lia)) as F1.
 pose proof (ok_budgetedG e HD H4 x1 rs F0 F1) as B1.
 destruct (place_state e x1 rs G bf t B1 G0) as (R1 & G1).
 split;[exact R1|]. split;[exact G1|]. split;[exact L1|]. split;[exact N1|].
 split;[exact (paid_massG e W H4 Hl u P x1 rs Hn A1 L)|].
 exact (proj1 (Forall_forall _ _) F1 _ (newL_last P x1 rs)).
Qed.
Theorem rect_merge e W x U K u rs g t : lin3x17_row.rowRect e W x U K ->
 let P:=dP e in let x1:=x (S u) in let b:=lastPaid P x1 rs in
 ladderG e W u 0 rs -> (3*length rs<=2*u+4)%nat -> (S u<=U)%nat -> (length rs<=K)%nat ->
 readyGap e (rs,sixGap P,Some g,None) ->
 Rise P x1 (lvOf P (rs,sixGap P,Some g,None)::t) (lvOf P (removelast (newL P x1 rs),ownOf P b,None,Some (keep P g b))::t) /\
 readyGap e (removelast (newL P x1 rs),ownOf P b,None,Some (keep P g b)) /\
 ladderG e W (S u) 0 (removelast (newL P x1 rs)) /\ length (removelast (newL P x1 rs))=length rs /\
 massG e W (cfL (dlam e) (S u) (length rs)) b /\ okG e b.
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) P x1 b L Hn0 HU HK G0. assert (Hn:(length rs<=S u)%nat) by lia.
 assert (A1:massG e W (dlam e^Z.of_nat (S u)) x1) by exact (Hin (S u) ltac:(lia)).
 assert (L1:ladderG e W (S u) 0 (newL P x1 rs)) by exact (ladder_newG e W H4 u P x1 rs Hn A1 L).
 assert (N1:length (newL P x1 rs)=S (length rs)) by apply newL_length.
 pose proof (lin3x17_row.ladder_okR e W U K Htest u rs 0 L ltac:(clear - Hn0;lia) ltac:(clear - HU;lia) ltac:(clear - HK;lia)) as F0.
 pose proof (lin3x17_row.ladder_okR e W U K Htest _ _ 0 L1 ltac:(lia) ltac:(lia) ltac:(lia)) as F1.
 pose proof (ok_budgetedG e HD H4 x1 rs F0 F1) as B1.
 pose proof (proj1 (Forall_forall _ _) F1 _ (newL_last P x1 rs)) as Ok. fold b in Ok.
 destruct (merge_state e x1 rs g t B1 G0 (proj2 (proj2 Ok))) as (R1 & G1).
 split;[exact R1|]. split;[exact G1|]. split;[exact (ladder_cutG _ _ _ _ _ L1)|].
 split;[rewrite cut_length,N1;lia|].
 split;[exact (paid_massG e W H4 Hl u P x1 rs Hn A1 L)|exact Ok].
Qed.
Theorem rect_carry e W x U K u rs3 G a b c u1 k1 u2 k2 : lin3x17_row.rowRect e W x U K ->
 let P:=dP e in let x4:=x (S u) in
 let g:=train_cost P b c in let gf:=save P G a b in let d:=lastPaid P x4 rs3 in
 let rs4:=removelast (newL P x4 rs3) in let G4:=(Z.to_N (token P d g)-2)%N in
 ladderG e W u 0 rs3 -> (3*length rs3<=2*u+4)%nat -> (S u<=U)%nat -> (length rs3<=K)%nat -> rich P G ->
 massG e W (cfL (dlam e) u1 k1) b -> massG e W (cfL (dlam e) u2 k2) c ->
 (3*k1<=2*u1+2)%nat -> (u1<=U)%nat -> (k1<=K)%nat -> (k2=k1 /\ u2=S u1)%nat -> (u2<=U)%nat -> (k2<=K)%nat ->
 0<=a<=dM e -> cfL (dlam e) u1 k1<=cfL (dlam e) (S u) (length rs3) ->
 fullRoute e x4 rs3 g gf /\ 0<=hitValue P d (Z.of_N g) /\ 4*hitValue P d (Z.of_N g)<=p4 (2*S P+2) /\
 0<=d<=dM e /\
 readyGap e (rs4,G4,None,None) /\ rich P G4 /\
 ladderG e W (S u) 0 rs4 /\ length rs4=length rs3.
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) P x4 g gf d rs4 G4 L3 Hn0 HU HK Ri Mb Mc Kb Ub Vb Kc Uc Vc Ba O1. assert (Hn:(length rs3<=S u)%nat) by (clear - Hn0;lia). destruct Kc as [-> ->].
 assert (A4:massG e W (dlam e^Z.of_nat (S u)) x4) by exact (Hin (S u) ltac:(lia)).
 assert (L4:ladderG e W (S u) 0 (newL P x4 rs3)) by exact (ladder_newG e W H4 u P x4 rs3 Hn A4 L3).
 assert (N4:length (newL P x4 rs3)=S (length rs3)) by apply newL_length.
 pose proof (lin3x17_row.ladder_okR e W U K Htest u rs3 0 L3 ltac:(lia) ltac:(lia) ltac:(lia)) as F3.
 pose proof (lin3x17_row.ladder_okR e W U K Htest _ _ 0 L4 ltac:(clear - Hl Hn0 N4 P x4;lia) ltac:(clear - HU;lia) ltac:(clear - HK Hl N4 P x4;lia)) as F4.
 pose proof (Htest _ _ b Kb Ub Vb Mb) as (Bb & _).
 pose proof (Htest (S u1) k1 c ltac:(lia) Uc Vc Mc) as (Bc & _).
 pose proof (proj1 (Forall_forall _ _) F4 _ (newL_last P x4 rs3)) as (Bd & _ & Mt). fold d in Bd,Mt.
 pose proof (paid_massG e W H4 Hl u P x4 rs3 Hn A4 L3) as Md. fold d in Md.
 pose proof (max_width _ HD) as MW. fold P in MW.
 assert (L0:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 assert (O:b<=d) by exact (mass_leG e W H4 Hl HW _ _ b d Mb Md O1).
 assert (P2:(2<=P)%nat) by (unfold P;lia).
 pose proof (hit_bounds P b c d P2 ltac:(clear - Bb Hl L0;lia) ltac:(clear - Bc Hl L0;lia) ltac:(clear - Bb Hl MW P;lia) ltac:(clear - Bc Hl MW P;lia) O ltac:(clear - Bd Hl MW P d;lia)) as Y0.
 pose proof (Hcert _ _ b c d Kb Mb Mc Y0) as Wn.
 assert (Sc:scanned e x4 rs3).
 { split;[exact (ok_budgetedG e HD H4 x4 rs3 F3 F4)|].
   split;[exact Mt|].
   fold P. fold d. change (lin3e257_gate.outR e x4 (length rs3)) with (exitR (dlam e) (dkap e) x4 (length rs3)). symmetry.
   apply (exit_alg (dlam e) (dkap e) x4 d (length rs3) (dlam e^Z.of_nat (S u-length rs3)*W) ltac:(clear - Hl;lia)).
   - unfold massG in A4. rewrite A4,(cf_split (dlam e) (S u) (length rs3)) by lia. ring.
   - unfold massG in Md. rewrite Md. unfold cfL. ring. }
 pose proof (route_full e G a b c x4 rs3 HD HR Sc Ri) as SF. cbv zeta in SF. fold P in SF. fold d in SF.
 destruct (SF ltac:(clear - Ba;lia) ltac:(clear - Bb Hl L0;lia) ltac:(clear - Bb Hl MW P;lia) ltac:(clear - Bc Hl L0;lia) ltac:(clear - Bc Hl MW P;lia) O ltac:(clear - Bd Hl MW P d;lia) Wn) as (Fu & Sh0 & Sh).
 fold g gf in Fu,Sh0,Sh.
 split;[exact Fu|]. split;[exact Sh0|]. split;[exact Sh|]. split;[(clear - Bb Bd Hl L0 O d;lia)|].
 destruct Fu as (_ & G41 & En). fold P in En. fold d in En.
 destruct En as (La & T0 & T2 & B0). cbv zeta in T2,B0. fold P in T2,B0.
 split.
 { change (lin3e34_tr.B0of P (dM e)<=Z.of_N G4). unfold G4. clear - T2 B0. lia. }
 split.
 { destruct La as (_ & La2 & _). exact (rich_return P d g HR ltac:(clear - Bb H4 Hl L0 O P T2 d g;lia) La2). }
 split;[exact (ladder_cutG _ _ _ _ _ L4)|].
 unfold rs4. rewrite cut_length,newL_length. clear - Hl P T2 d g;lia.
Qed.
End lin3ex6u_c_h42_rect.

Module lin3ex6u_c_h50_bridge.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e537_cross lin3e34_tr lin3e27_geo lin3h22_values
 lin3h22_general lin3h32_line lin3e229_hit lin3e582_route lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e530_ledger lin3e566_core
 lin3h50_bridge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Section Bridge.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : lin3x17_row.rowRect e W x U K.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Local Notation r := (x 0%nat).
Lemma base_mass : vL l kp r=W.
Proof.
 destruct R as (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat ltac:(lia)) as A.
 unfold massG in A. change (l^Z.of_nat 0) with 1 in A. lia.
Qed.
Theorem rect_input u : (u<=U)%nat -> x u=rowIn e r u.
Proof.
 intro H. destruct R as (_ & _ & _ & Hl & _ & Hin & _).
 apply (vL_inj l kp);[lia|]. unfold rowIn. rewrite vL_input,base_mass. exact (Hin u H).
Qed.
Lemma input_mass u : massG e W (l^Z.of_nat u) (rowIn e r u).
Proof. unfold massG,rowIn. rewrite vL_input,base_mass. reflexivity. Qed.
Lemma tag_mass Q : forall j, (j<=Q)%nat -> massG e W (cfL l Q j) (tagged l kp r (S Q) j).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 induction Q as [|Q IH];intros j J.
 - replace j with 0%nat by lia. rewrite first_tagged by lia. rewrite cf_zero. apply input_mass.
 - induction j as [|j IHj].
   + rewrite first_tagged by lia. rewrite cf_zero. apply input_mass.
   + rewrite advance_tagged by lia. rewrite cf_next by lia.
     apply mass_mixG;[apply IHj|apply IH];lia.
Qed.
Lemma tag_pass Q j : tagged l kp r (S Q) j=passAt l kp r Q j.
Proof. unfold tagged. rewrite Nat.sub_succ,Nat.sub_0_r. reflexivity. Qed.
Lemma ladder_tags Q m : forall k, (k+m<=S Q)%nat -> ladderG e W Q k (map (tagged l kp r (S Q)) (seq k m)).
Proof.
 induction m as [|m IH];intros k H;[exact I|].
 cbn [seq map ladderG]. split;[apply tag_mass;lia|apply IH;lia].
Qed.
Lemma ladder_list u : ladderG e W u 0 (rowList e r (S u)).
Proof. unfold rowList,ledger. apply ladder_tags. pose proof (Nat.div_lt (S u) 2). lia. Qed.
Lemma ladder_list_at u v : v=S u -> ladderG e W u 0 (rowList e r v).
Proof. intros ->. apply ladder_list. Qed.
Lemma list_length u : length (rowList e r u)=(u/2)%nat.
Proof. unfold rowList,ledger. rewrite length_map,length_seq. reflexivity. Qed.
Lemma half_le u : (u/2<=u)%nat.
Proof. apply Nat.Div0.div_le_upper_bound;lia. Qed.
Lemma list_ok u : (u<=S U)%nat -> (u/2<=S K)%nat -> Forall (okG e) (rowList e r u).
Proof.
 intros H1 H2. destruct R as (_ & _ & _ & _ & _ & _ & Htest & _).
 destruct u as [|u];[constructor|].
 apply (lin3x17_row.ladder_okR e W U K Htest u _ 0 (ladder_list u));rewrite ?list_length;[|lia|lia].
 pose proof (half_le (S u)). pose proof (Nat.Div0.mul_div_le (S u) 2). lia.
Qed.
Lemma new_list u : newL P (rowIn e r u) (rowList e r u)=map (tagged l kp r (S u)) (seq 0 (S (u/2))).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 unfold rowIn,rowList. rewrite rewrite_ledger;[reflexivity|lia|apply half_le].
Qed.
Lemma new_ok u : (u<=U)%nat -> (u/2<=K)%nat -> Forall (okG e) (newL P (rowIn e r u) (rowList e r u)).
Proof.
 intros H1 H2. destruct R as (_ & _ & _ & _ & _ & _ & Htest & _).
 rewrite new_list.
 apply (lin3x17_row.ladder_okR e W U K Htest u _ 0 (ladder_tags u (S (u/2)) 0 ltac:(pose proof (half_le u);lia)));
  rewrite ?length_map,?length_seq;[|lia|lia].
 pose proof (half_le u). pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
Theorem rect_fund u : (u<=U)%nat -> (u/2<=K)%nat -> rowFund e r u.
Proof.
 intros H1 H2. pose proof (new_ok u H1 H2) as F1.
 destruct R as (HD & _ & H4 & _).
 split;[exact (ok_budgetedG e HD H4 _ _ (list_ok u ltac:(lia) ltac:(lia)) F1)|].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) F1 _ (newL_last P _ _)))).
Qed.
Lemma price_mass u : massG e W (cfL l u (u/2)) (rowPrice e r u).
Proof. unfold rowPrice. rewrite <-tag_pass. apply tag_mass. apply half_le. Qed.
Theorem rect_hit m : (2*m+4<=U)%nat -> (m+2<=K)%nat ->
 let n:=(2*m+1)%nat in
 route P (rowPrice e r (n+3)) (feeAt e r n) /\
 0<=hitValue P (rowPrice e r (n+3)) (Z.of_N (feeAt e r n)) /\
 4*hitValue P (rowPrice e r (n+3)) (Z.of_N (feeAt e r n))<=p4 (2*S P+2).
Proof.
 intros H1 H2 n. pose proof R as R0. destruct R0 as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 set (G:=Z.to_N (4096*(p4 P*p4 P))).
 assert (Ri:rich P G).
 { unfold rich,G. rewrite Z2N.id;[lia|]. pose proof (Z.square_nonneg (p4 P)). lia. }
 assert (D2:((2*m+4)/2=m+2)%nat) by (replace (2*m+4)%nat with ((m+2)*2)%nat by lia;apply Nat.div_mul;lia).
 assert (D6:((2*m+2)/2=m+1)%nat) by (replace (2*m+2)%nat with ((m+1)*2)%nat by (clear;lia);apply Nat.div_mul;(clear;lia)).
 assert (D7:((2*m+3)/2=m+1)%nat) by (symmetry;apply (Nat.div_unique _ _ _ 1);lia).
 pose proof (price_mass (2*m+2)) as Mb. rewrite D6 in Mb.
 pose proof (price_mass (2*m+3)) as Mc. rewrite D7 in Mc.
 pose proof (Hin 0%nat ltac:(lia)) as M0. pose proof (Htest 0%nat 0%nat r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite cf_zero;exact M0)) as ((B0 & B1) & _).
 assert (L0:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (lin3ex6u_c_h42_rect.rect_carry e W x U K (2*m+3) (rowList e r (2*m+4)) G 0 (rowPrice e r (2*m+2)) (rowPrice e r (2*m+3))
   (2*m+2) (m+1) (2*m+3) (m+1) R) as C. cbv zeta in C.
 rewrite (rect_input (S (2*m+3)) ltac:(clear - H1;lia)) in C.
 replace (S (2*m+3)) with (2*m+4)%nat in C by lia.
 rewrite list_length,D2 in C.
 destruct (C (ladder_list_at (2*m+3) (2*m+4) ltac:(clear;lia)) ltac:(clear;lia) ltac:(clear - H1;lia) ltac:(clear - H2;lia) Ri Mb Mc ltac:(clear;lia) ltac:(clear - H1;lia) ltac:(clear - H2;lia) ltac:(clear;lia) ltac:(clear - H1;lia) ltac:(clear - H2;lia) ltac:(clear - B0 B1 Hl L0;lia)
   ltac:(apply cf_order;(clear - Hl;lia))) as ((_ & _ & (Ro & _)) & Y0 & Y1 & _).
 pose proof (proj1 (price_position e r (2*m+4) ltac:(lia))) as PP.
 rewrite PP in Ro. rewrite ?PP in Y0. rewrite ?PP in Y1.
 unfold n,feeAt.
 replace (2*m+1+3)%nat with (2*m+4)%nat by (clear;lia).
 replace (S (2*m+1)) with (2*m+2)%nat by lia. replace (S (2*m+2)) with (2*m+3)%nat by lia.
 split;[exact Ro|]. split;[exact Y0|exact Y1].
Qed.
Theorem rect_route h : (8+4*h<=U)%nat -> (4+2*h<=K)%nat ->
 route P (rowPrice e r (localDate h+3)) (feeAt e r (localDate h)).
Proof.
 intros H1 H2. pose proof (rect_hit (2*h+2) ltac:(lia) ltac:(lia)) as (A & _). cbv zeta in A.
 unfold localDate. replace (5+4*h)%nat with (2*(2*h+2)+1)%nat by lia. exact A.
Qed.
Theorem rect_paid h : (8+4*h<=U)%nat -> (4+2*h<=K)%nat -> routePaid e r h.
Proof.
 intros H1 H2. split;[|exact (rect_route h H1 H2)].
 intros u Hu. unfold localDate in Hu. apply rect_fund;[lia|].
 apply Nat.Div0.div_le_upper_bound;lia.
Qed.
Theorem rect_lone : loneAdmission e r.
Proof. exact (rect_fund 0 ltac:(lia) ltac:(cbn;lia)). Qed.
Theorem rect_bill : (4<=U)%nat -> (2<=K)%nat -> initialBill e r.
Proof.
 intros H1 H2. pose proof (rect_hit 0 ltac:(lia) ltac:(lia)) as (A & _ & B). cbv zeta in A,B.
 change (2*0+1+3)%nat with 4%nat in A,B. change (2*0+1)%nat with 1%nat in A,B.
 split;[|exact (conj A B)].
 intros h Hh. apply rect_fund;[lia|]. apply Nat.Div0.div_le_upper_bound;lia.
Qed.
Theorem ladder_exact u rs : forall k, ladderG e W u k rs -> (k+length rs<=S u)%nat ->
 rs=map (tagged l kp r (S u)) (seq k (length rs)).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 induction rs as [|a rs IH];intros k L H;[reflexivity|].
 cbn [length] in H. destruct L as [A L]. cbn [length seq map]. f_equal;[|exact (IH _ L ltac:(lia))].
 apply (vL_inj l kp);[lia|]. pose proof (tag_mass u k ltac:(lia)) as B. unfold massG in A,B. lia.
Qed.
Theorem ladder_ledger u rs : ladderG e W u 0 rs -> length rs=(S u/2)%nat -> rs=rowList e r (S u).
Proof.
 intros L N. unfold rowList,ledger. rewrite <-N. apply ladder_exact;[exact L|].
 rewrite N. pose proof (half_le (S u)). lia.
Qed.
End Bridge.
End lin3ex6u_c_h50_bridge.

Module lin3h36_four.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h17_limit lin3e41_tow lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e9_inv
 lin3e237_amount lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h20_admt lin3h22_values lin3e516_digit lin3e41_fin lin3e252_poly
 lin3e252_range lin3e252_link lin3e302_pure lin3e252_amount lin3h32_band.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Definition W4 (ka:nat) (c0:Z) : Z := factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka)).
Definition e4 (ka w:nat) : ldat := d4K ka (ka+9) (S (ka+9)) w.
Lemma lam3_sixteen : 16<=lam3.
Proof. rewrite lin3e252_poly.lam3_num. lia. Qed.
Lemma lam4_low : 4<=lamT 2.
Proof.
 rewrite lin3e252_link.lam4_eq. unfold lamNext,muL. pose proof lam3_sixteen as L.
 rewrite Z.pow_2_r. nia.
Qed.
Lemma vL_le l kp a b A B Wq : 2<=l -> 0<=Wq -> vL l kp a=A*Wq -> vL l kp b=B*Wq -> A<=B -> a<=b.
Proof.
 intros L W0 Ea Eb AB. unfold vL in *.
 assert (H:0<=(B-A)*Wq) by (apply Z.mul_nonneg_nonneg;lia).
 apply (Z.mul_le_mono_pos_l a b (l-1));[lia|]. lia.
Qed.
Lemma alg4 (f1 f2 s c c0:Z) : c*(f1*(f2*(c0*s)))=f1*(f2*(c*c0*s)).
Proof. ring. Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma top_mass ka U' : (9<=ka)%nat -> (4*(U'+9)+24<=811)%nat ->
 let X:=budget4 ka (budget3 ka (@lin3h20_admt.core0 true ka U')) in
 vL (lamT 2) (kapT ka 2) X=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(wt U'*seed ka)) /\
 lin3e40_w4.lo4K ka<=X<=lin3e40_w4.M4K ka /\ 0<=factor (upperP ka) lam2*(wt U'*seed ka).
Proof.
 intros K HU X. assert (K6:(6<=ka)%nat) by lia. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3h17_limit.origin_small ka (4*U'+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U' K6 H)) as [[Lo _] Sg].
 pose proof (triple_factor ka (@lin3h20_admt.core0 true ka U') ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 assert (L3:0<=lo3K ka).
 { pose proof (lvg3_T ka K3) as (_ & _ & _ & L3 & _). exact L3. }
 assert (R9:2^1100*lam3*wt U'<=wt (U'+9)).
 { rewrite (wt_add U' 9). change (Z.of_nat 9) with 9.
   apply Z.mul_le_mono_nonneg_r;[pose proof (wt_pos U');lia|exact lam3_room]. }
 pose proof (lin3h32_band.third_room ka (wt U') _ (U'+9)%nat K HU T ltac:(lia) (wt_pos U') R9) as T4.
 pose proof (fourth_range ka _ K3 T4) as [B _].
 pose proof (fourth_factor ka (budget3 ka (@lin3h20_admt.core0 true ka U')) K3) as F. cbv zeta in F.
 rewrite <-factor4L,T in F. rewrite T in Sg.
 split;[exact F|]. split;[exact B|exact Sg].
Qed.
Lemma base_sign ka : (9<=ka)%nat -> 0<=factor (upperP ka) lam2*seed ka.
Proof.
 intro K. destruct (top_mass ka 0 K ltac:(lia)) as (_ & _ & Sg). pose proof (wt_pos 0) as W0.
 revert Sg W0. generalize (factor (upperP ka) lam2),(seed ka),(wt 0). intros f s w Sg W0.
 replace (f*(w*s)) with (w*(f*s)) in Sg by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) Sg).
Qed.
Lemma unit_sign ka : (9<=ka)%nat -> 0<=factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka).
Proof.
 intro K. pose proof (lin3e302_positive.factor_pos (upstairs ka) lam3 ltac:(pose proof lam3_sixteen;lia)).
 pose proof (base_sign ka K). apply Z.mul_nonneg_nonneg;lia.
Qed.
End lin3h36_four.

Module lin3h41_mass.
Import Znumtheory Zpow_facts lin3e41_tow lin3e288_reserve lin3e271_full lin3e34_tr lin3e27_geo lin3e525_tick lin3e257_div lin3h32_line lin3h40_route
 lin3h40_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma cf_mu l u k : (k<=u)%nat -> cfL l (S u) (S k)=muL l*cfL l u k.
Proof.
 intro H. unfold cfL. replace (S u-S k)%nat with (u-k)%nat by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma cf_lam l u k : (k<=u)%nat -> cfL l (S u) k=l*cfL l u k.
Proof.
 intro H. unfold cfL. replace (S u-k)%nat with (S (u-k)) by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma cf_four l u k : (k<=u)%nat -> cfL l (S (S (S (S u)))) (S (S k))=lamNext l*cfL l u k.
Proof.
 intro H. rewrite (cf_mu l (S (S (S u))) (S k)) by lia. rewrite (cf_mu l (S (S u)) k) by lia.
 rewrite (cf_lam l (S u) k) by lia. rewrite (cf_lam l u k) by lia. unfold lamNext.
 generalize (muL l),(cfL l u k). intros m c. ring.
Qed.
Section RowSeq.
Variable e : ldat.
Variable x : nat -> Z.
Local Notation P := (dP e).
Definition qrowR (u:nat) (rs:list Z) (G:N) : lst :=
 let x1:=x (S u) in let x2:=x (S (S u)) in let x3:=x (S (S (S u))) in
 let rs1:=newL P x1 rs in let pa:=lastPaid P x1 rs in
 let rs2:=removelast (newL P x2 rs1) in let pb:=lastPaid P x2 rs1 in
 let rs3:=newL P x3 rs2 in let pc:=lastPaid P x3 rs2 in
 (rs3,sixGap P,Some (train_cost P pb pc),Some (save P G pa pb)).
Definition crsR (u:nat) (rs:list Z) (G:N) : list Z :=
 match qrowR u rs G with (rs3,_,_,_) => removelast (newL P (x (S (S (S (S u))))) rs3) end.
Definition cGR (u:nat) (rs:list Z) (G:N) : N :=
 match qrowR u rs G with
 | (rs3,_,Some g,_) => (Z.to_N (token P (lastPaid P (x (S (S (S (S u))))) rs3) g)-2)%N
 | _ => 0%N end.
Definition cvR (u:nat) (rs:list Z) (G:N) : Z :=
 match qrowR u rs G with
 | (rs3,_,Some g,Some gf) => further P (lastPaid P (x (S (S (S (S u))))) rs3) g gf
 | _ => 0 end.
Definition fullR (u:nat) (rs:list Z) (G:N) : Prop :=
 match qrowR u rs G with
 | (rs3,_,Some g,Some gf) => fullRoute e (x (S (S (S (S u))))) rs3 g gf
 | _ => False end.
Fixpoint sttR (m u:nat) (rs:list Z) (G:N) : nat*list Z*N :=
 match m with
 | O => (u,rs,G)
 | S m' => sttR m' (S (S (S (S u)))) (crsR u rs G) (cGR u rs G)
 end.
Definition xinR (u:nat) (rs:list Z) (G:N) (m:nat) : Z :=
 let '(um,rsm,Gm):=sttR m u rs G in cvR (S (S (S (S um)))) (crsR um rsm Gm) (cGR um rsm Gm).
Lemma xinR_S u rs G m : xinR u rs G (S m)=xinR (S (S (S (S u)))) (crsR u rs G) (cGR u rs G) m.
Proof. reflexivity. Qed.
End RowSeq.
End lin3h41_mass.

Module lin3h41_class.
Import Zpow_facts lin3e38_k2 lin3e35_kap lin3e93_sweep lin3e41_tow lin3e39_inst lin3e20_zone lin3e9_inv lin3e27_geo lin3h15_e504_hist lin3h20_admt
 lin3e516_digit lin3e38_lvl lin3e42_fast lin3h32_line lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h40_row Znumtheory.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT.
Lemma lam_four i : (4 | lamT i).
Proof.
 induction i as [|i IH].
 - exists 17079353344. reflexivity.
 - cbn [lamT]. destruct IH as [q E]. rewrite E. unfold lamNext. exists (q*muL (q*4)*(q*4*muL (q*4))). rewrite Z.pow_2_r. generalize (muL (q*4)). intro m. ring.
Qed.
Local Opaque lamT.
Lemma tower_coprime i : rel_prime 4 (15*(lamT i-1)).
Proof.
 destruct (lam_four i) as [q E]. rewrite E.
 apply bezout_rel_prime. apply (Bezout_intro _ _ _ (4-15*q) 1). ring.
Qed.
Theorem upper_class ka i cl h0 kc jc kk j W c v :
 (3<=ka)%nat -> (2*S j<=PbK ka)%nat -> (mZ j | 15*W) ->
 massG (lin3e267_class.descriptor ka i cl h0 kc jc kk) W c v -> v mod mZ j=residue ka j i.
Proof.
 intros K J DW M.
 assert (HR:(kapT ka (S i)+(lamT (S i)-1)*residue ka j i) mod mZ j=0).
 { unfold residue. apply lin3e39_inst.res_modc;[apply mZ_pos|]. exact (lin3e39_inst.res_tower ka j (S i) K J). }
 pose proof (lin3e516_digit.class_divides j _ _ (residue ka j i) v HR (tower_coprime (S i))) as CD.
 assert (E:residue ka j i mod mZ j=residue ka j i) by (unfold residue;apply Z.mod_mod;pose proof (mZ_pos j);lia).
 rewrite E in CD. apply (proj2 CD). unfold massG in M. cbn [dlam dkap lin3e267_class.descriptor] in M. rewrite M.
 destruct DW as [q Q]. exists (c*q). replace (15*(c*W)) with (c*(15*W)) by ring. rewrite Q. ring.
Qed.
End lin3h41_class.

Module lin3h51_adm.
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_ncfz lin3e581_range lin3e267_class lin3e270_range lin3h41_class.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition towerD ka i a b w := descriptor ka i ucb3 (span ka i) a b w.
End lin3h51_adm.

Module lin3h11_token.
Import Individual62 lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e82_tok lin3m2_ahalf lin3e257_gate lin3b1_jump lin3s3_ret lin3e9_inv
 lin3e34_tr lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost lin3r_rules
 lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret
 lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e13_turn lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_back
 lin3h08_path lin3e235_price lin3e351_odd lin3e351_mass lin3e529_amount lin3e233_pass lin3e233_end lin3e233_train lin3e233_mark lin3e233_middle
 lin3e234_fall lin3h09_down lin3h09_side lin3h10_exit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque mass stopMass stopValue thirdGap.
Definition exitToken q p I B :=
 (Z.of_nat (B+olen1 (lastObj p (paidG p)))-p4 p-43-32*train3 p I+128*p4 (z3 q p)
  +lin3e190_merge.bias [] (3+z3 q p) tE)%Z.
Definition leafT q p b v dst l Bs I B :=
 lin3e233_middle.middle q I /\ (2<=exitToken q p I B)%Z /\
 (8*p4 (3+z3 q p)<=Z.of_nat (evenRemainG q p I b))%Z /\
 dst=overflow3 l Bs (3+z3 q p) (Z.to_N (exitToken q p I B)) (evenRemainG q p I b) v.
Lemma leaf_exact P x g gf p b v Rt c l Bs s m :
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 scales3 q p -> paidG p<=b -> (16*p4 (3+z3 q p)<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 measured_child P x g s m ->
 stoppedOdd q (den Rt 0inf) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ leafT q p b v dst l Bs (stopValue P x g gf) (stopMass P x g gf).
Proof.
 intros q G A Paid High E Meas (H & M & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 set (I:=atOdd q s G) in *.
 destruct (odd_exact q j h s G ltac:(destruct A;lia) H M) as (X & RX & Cells & Eq).
 fold I in RX,Cells,Eq.
 pose proof (paidG_eq p) as PU.
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> v)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 rewrite <-E',Eq,tail_any.
 destruct (vobjXC_ok _ _ _ (end3 q p I (paidG p) A M (Z.eq_le_incl _ _ (eq_sym PU))) X _ RX
   (ls l (btoks Bs)) (B-(cellsFN F j+h)) ([S0]^^(b-paidG p) *> v)) as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T.
 destruct (down_any q p I b W Z u A M High Y l Bs v) as (a & Ge & Tail & Price & End).
 pose proof (fits_stop F s (N.to_nat m) (N.to_nat G) (or_intror eq_refl) (proj1 Meas)) as Fit.
 change (cellsFN F j+h<=B) in Fit.
 fold F in Cells. rewrite Cells in T. fold F in T.
 assert (Full:full KE [] W u (N.to_nat Z+(b-paidG p))=B+olen1 (lastObj p (paidG p))+(b-paidG p)).
 { pose proof (f_equal (fun x=>x+(b-paidG p)) T) as T1. cbv beta in T1.
   unfold full. rewrite Nat.add_assoc. etransitivity;[exact T1|]. unfold lastObj. lia. }
 rewrite Full in Price.
 assert (Tok:Z.of_N a=exitToken q p I B).
 { unfold exitToken. unfold evenValueG in Price. lia. }
 destruct (stop_numbers _ _ _ gf _ _ Meas) as [I0 E0]. fold q G in I0,E0. fold F B in E0. fold I in I0.
 rewrite <-I0,<-E0.
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Run End)|].
 split;[exact M|]. split;[lia|]. split;[exact Tail|].
 rewrite <-Tok,N2Z.id. reflexivity.
Qed.
Fixpoint valT (ds:list ldat) (ss:list lst) r {struct ds} : Z :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => stopValue (dP d) (outR d r (length rs)) g gf
    | _::_ => valT t z (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_ => 0%Z
 end.
Fixpoint massT (ds:list ldat) (ss:list lst) r {struct ds} : nat :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => stopMass (dP d) (outR d r (length rs)) g gf
    | _::_ => massT t z (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_ => 0
 end.
Definition tokT ds ss r p := exitToken (lin3e279_rows.child_size ds) p (valT ds ss r) (massT ds ss r).
Definition gapT ds ss r p b := evenRemainG (lin3e279_rows.child_size ds) p (valT ds ss r) b.
Fixpoint fallenT ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ leafT (S (Pnx P)) p b v0 dst l Bs (stopValue P x g gf) (stopMass P x g gf)
    | _::_=>fallenT tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque leafT stoppedOdd left_labels measured_child.
Theorem rows_overT ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> paidG p<=b -> (16*p4 (3+z3 (child_size ds) p)<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ fallenT ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H Paid B E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (leaf_exact (dP d) _ g gf p b v Rt c l Bs a m H Paid B E Z0 T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H Paid B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Local Transparent leafT.
Lemma leaf_bound q p b I B : scales3 q p -> lin3e233_middle.middle q I -> (2<=exitToken q p I B)%Z ->
 (2<=Z.to_N (exitToken q p I B))%N /\
 exitBoundG (3+z3 q p) b (Z.to_N (exitToken q p I B)) (evenRemainG q p I b).
Proof.
 intros H Mid Two. split;[lia|]. split;[|split].
 - pose proof (paidG_eq p) as PU.
   refine (returned_large q p I (paidG p) (B+olen1 (lastObj p (paidG p))) _ H Mid ltac:(lia) _).
   rewrite Z2N.id by lia. unfold exitToken. lia.
 - exact (spend_any q p I b H Mid).
 - exact (reserve_any q p I b H Mid).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Theorem restoreT ds ss r s n l p b v0 dst :
 scales3 (child_size ds) p ->
 fallenT ds ss r s n l p b v0 dst ->
 exists Bs, (2<=Z.to_N (tokT ds ss r p))%N /\
 (8*p4 (3+z3 (child_size ds) p)<=Z.of_nat (gapT ds ss r p b))%Z /\ ge2 Bs /\
 exitBoundG (3+z3 (child_size ds) p) b (Z.to_N (tokT ds ss r p)) (gapT ds ss r p b) /\
 dst=overflow3 l Bs (3+z3 (child_size ds) p) (Z.to_N (tokT ds ss r p)) (gapT ds ss r p b) v0 /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Mid & Two & Tail & ->).
   destruct (leaf_bound _ p b _ _ H Mid Two) as (Low & Bd).
   exists Bs. refine (conj Low (conj Tail (conj Y (conj Bd (conj eq_refl _))))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) H T) as (Us & Low & Price & Ge & Bd & Run & A).
   exists (Us++Bs). split;[exact Low|]. split;[exact Price|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact Bd|]. split.
   + unfold overflow3 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Theorem exit_stepT n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 let a:=Z.to_N (tokT (d::ds) (row::t) rr p) in let g:=gapT (d::ds) (row::t) rr p b in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 f<=Z.of_nat b)%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, (2<=a)%N /\ (8*p4 f<=Z.of_nat g)%Z /\ exitBoundG f b a g /\
 c -[tm]->+ dst /\
 irrFar n Fb false f g r (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f a g E Size Paid High Young Room H (F & R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid & Path & u & x & Carry & Stop).
 destruct (rows_overT _ _ _ _ _ _ R p b r mid Size Paid High Far Stop) as (mid2 & Run & Fall).
 destruct (restoreT _ _ _ _ _ _ _ _ _ _ Size Fall) as (Bs & Low & Price & Ge & Bd & -> & Gap).
 change (2<=a)%N in Low. change (8*p4 f<=Z.of_nat g)%Z in Price. change (exitBoundG f b a g) in Bd.
 change (mid -[tm]->+ overflow3 (freeLeftT n Fb Q) Bs f a g r) in Run.
 assert (Z1:Fin (lin3m2_ahalf.WOv f *> [S0]^^g *> r)).
 { apply Fin_app. apply Fin_pow. exact F. }
 destruct Z1 as (R' & U).
 specialize (Gap (N.to_nat a-2) R' (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat a-2) (lin3m2_ahalf.WOv f *> [S0]^^g *> r)) in Gap.
 replace (N.of_nat (N.to_nat a-2+2)) with a in Gap by (clear - Low;lia).
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f *> [S0]^^g *> r) R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 rewrite over_frozen in Run by exact Low. rewrite left_true,free_true in *.
 exists last. refine (conj Low (conj Price (conj Bd (conj _ (conj F (ex_intro _ R' (conj U A))))))).
 exact (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Move)).
Qed.
End lin3h11_token.

Module lin3h12_route.
Import Individual62 lin3r_rules lin3e41_tow lin3e582_path lin3e281_clear lin3e20_zone lin3e279_rows lin3e233_train lin3e242_limit lin3e242_fall
 lin3e240_guard lin3e537_drive lin3e299_loose lin3e306_contact lin3e539_unwind lin3e233_mark lin3e577_tick lin3h11_token lin3e93_sweep.
Local Open Scope nat_scope.
Lemma four_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma four_lt a b : a<b -> (4*p4 a<=p4 b)%Z.
Proof. intro H. pose proof (four_le (S a) b H) as M. rewrite !p4_eq in *. rewrite Nat2Z.inj_succ,Z.pow_succ_r in M by lia. exact M. Qed.
Inductive routeAtD (P:nat) (r:Z) : bool -> nat -> nat -> list lev -> bool -> nat -> nat -> list lev -> Prop :=
| ascendD death s g z w : goesUp P r z w -> routeAtD P r death s g z death s g w
| exitD d ds row ss p b :
   let j:=lin3e279_rows.child_size (d::ds) in
   dP d=P -> shortPath d ds row ss r -> scales3 j p ->
   routeAtD P r true (S (S p)) b (zoneT (d::ds) (row::ss) [])
     false (3+z3 j p) (gapT (d::ds) (row::ss) r p b)
     (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N (tokT (d::ds) (row::ss) r p))) [])
| frozenD ds ss C x v p g :
   let q:=PEof C in
   let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
   let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
   drives P ds ss r C x v -> scales4 q p ->
   routeAtD P r false (S p) g (zoneT ds ss [loose C v])
     true (finalSize q p) (Z.to_nat (rest4 q p D g)) (refill ds ss r (Z.to_nat (credit4 q p D B))).
Lemma route_orderD P r a s g z b e h w : routeAtD P r a s g z b e h w ->
 (s=e /\ g=h /\ a=b) \/ (s<e /\ a=negb b).
Proof.
 intros [death s0 g0 z0 w0 U|d ds row ss p b0 j E H S0a|ds ss C x v p g0 q D B Dr Sc].
 - left. auto.
 - right. unfold z3. split;[lia|reflexivity].
 - right. unfold finalSize. split;[lia|reflexivity].
Qed.
Fixpoint routeActionsD P (f:nat->Z) u k a s g z b e h w : Prop :=
 match k with
 | 0=>a=b /\ s=e /\ g=h /\ z=w
 | S l=>exists a1 s1 g1 z1, routeAtD P (f u) a s g z a1 s1 g1 z1 /\
      routeActionsD P f (S u) l a1 s1 g1 z1 b e h w
 end.
Lemma actions_orderD P f k : forall u a s g z b e h w,
 routeActionsD P f u k a s g z b e h w -> s<=e.
Proof.
 induction k as [|k IH];intros u a s g z b e h w T.
 - destruct T as (_ & -> & _). lia.
 - destruct T as (a1 & s1 & g1 & z1 & St & T).
   pose proof (route_orderD _ _ _ _ _ _ _ _ _ _ St). pose proof (IH _ _ _ _ _ _ _ _ _ T). lia.
Qed.
Lemma actions_joinD P f k : forall u m a s g z a1 s1 g1 z1 b e h w,
 routeActionsD P f u k a s g z a1 s1 g1 z1 -> routeActionsD P f (u+k) m a1 s1 g1 z1 b e h w ->
 routeActionsD P f u (k+m) a s g z b e h w.
Proof.
 induction k as [|k IH];intros u m a s g z a1 s1 g1 z1 b e h w A B.
 - destruct A as (-> & -> & -> & ->). rewrite Nat.add_0_r in B. exact B.
 - destruct A as (a2 & s2 & g2 & z2 & St & A). exists a2,s2,g2,z2. split;[exact St|].
   apply (IH (S u) m _ _ _ _ a1 s1 g1 z1);[exact A|]. replace (S u+k) with (u+S k) by lia. exact B.
Qed.
Section Run.
Variable St : nat -> bool -> nat -> nat -> list lev -> Q*tape -> Prop.
Variable P : nat.
Variable f : nat -> Z.
Variable ok : nat -> Prop.
Hypothesis step : forall J a s g z a1 s1 g1 z1 c, ok J ->
 routeAtD P (f J) a s g z a1 s1 g1 z1 -> (s<s1 -> (32*p4 s1<=Z.of_nat g)%Z) ->
 St J a s g z c ->
 exists dst, c -[tm]->* dst /\ St (S J) a1 s1 g1 z1 dst /\
  (s<s1 -> g1<=g /\ (Z.of_nat g-16*p4 s1<=Z.of_nat g1)%Z).
Theorem run_general k : forall J a s g z b e h w c g0,
 routeActionsD P f J k a s g z b e h w ->
 (forall i, J<=i<J+k -> ok i) ->
 (38*p4 e<=Z.of_nat g0)%Z -> (Z.of_nat g0-24*p4 s<=Z.of_nat g)%Z -> g<=g0 ->
 St J a s g z c ->
 exists dst, c -[tm]->* dst /\ St (J+k) b e h w dst /\
  (Z.of_nat g0-24*p4 e<=Z.of_nat h)%Z /\ h<=g.
Proof.
 induction k as [|k IH];intros J a s g z b e h w c g0 A Ok Res Inv Le Y.
 - destruct A as (-> & -> & -> & ->). exists c. rewrite Nat.add_0_r.
   exact (conj (evstep_refl _ _) (conj Y (conj Inv (le_n _)))).
 - destruct A as (a1 & s1 & g1 & z1 & V & A).
   pose proof (actions_orderD _ _ _ _ _ _ _ _ _ _ _ _ A) as Ord.
   pose proof (four_le _ _ Ord) as M.
   assert (Pay:s<s1 -> (32*p4 s1<=Z.of_nat g)%Z).
   { intro L. pose proof (four_lt _ _ L). lia. }
   destruct (step J a s g z a1 s1 g1 z1 c (Ok J ltac:(lia)) V Pay Y) as (mid & Run & Y1 & Gap).
   assert (G1:(Z.of_nat g0-24*p4 s1<=Z.of_nat g1)%Z /\ g1<=g).
   { destruct (route_orderD _ _ _ _ _ _ _ _ _ _ V) as [(-> & -> & _)|(L & _)].
     - split;[exact Inv|lia].
     - destruct (Gap L) as (G1 & G2). pose proof (four_lt _ _ L). split;lia. }
   destruct G1 as (G1 & G2).
   destruct (IH (S J) a1 s1 g1 z1 b e h w mid g0 A ltac:(intros i Hi;apply Ok;lia) Res G1 ltac:(lia) Y1)
     as (dst & Run2 & Y2 & Inv2 & Le2).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Run2)|].
   replace (J+S k) with (S J+k) by lia. split;[exact Y2|]. split;[exact Inv2|lia].
Qed.
End Run.
Local Opaque goesUp lin3h05_origin.roomAtO.
End lin3h12_route.

Module lin3h50_lift.
Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e521_scale lin3e551_read
 lin3e558_quiet lin3e558_action lin3e558_chain lin3e565_seed lin3e566_stream lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_ready
 lin3e570_block lin3e570_chain lin3e566_core lin3e257_budget lin3e258_forecast lin3e274_return lin3e281_clear lin3e280_gap lin3e540_visit
 lin3e582_tick lin3e582_route lin3e582_child lin3e582_rows lin3e582_flow lin3e552_scan lin3e565_pass lin3e561_cash lin3e583_lift lin3e583_block.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Lemma action_still P r a p z b e w : actionAt P r a p z b e w -> p=e -> Rise P r z w /\ a=b.
Proof.
 intros H E. destruct H.
 - split;[assumption|reflexivity].
 - exfalso. pose proof (short_grows j p). unfold e in E. lia.
 - exfalso. unfold dbHeight,lin3e371_end.endHeight in E. lia.
Qed.
Lemma rows_still P f k : forall u a p z b w g,
 rowActions P f u k a p z b p w -> a=b /\ routeActionsD P f u k a p g z a p g w.
Proof.
 induction k as [|k IH];intros u a p z b w g A.
 - destruct A as (-> & _ & ->). split;[reflexivity|]. repeat split;reflexivity.
 - destruct A as (c & i & t & V & R).
   pose proof (route_order _ _ _ _ _ _ _ _ (include_action _ _ _ _ _ _ _ _ V)) as O1.
   pose proof (lin3e565_chain.actions_order _ _ _ _ _ _ _ _ _ _ R) as O2.
   assert (i=p) by lia. subst i.
   destruct (action_still _ _ _ _ _ _ _ _ V eq_refl) as (Ri & ->).
   destruct (IH _ _ _ _ _ _ g R) as (-> & T). split;[reflexivity|].
   exists b,p,g,t. split;[|exact T].
   exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri)).
Qed.
Theorem transfer_routeD d r rs g gf a p y z b e h w :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 routeAtD (Pnx P) (further P (lastPaid P r rs) g gf) a p y z b e h w ->
 routeAtD P r a p y (lvOf P s::z) b e h (lvOf P (afterCarry P r rs g)::w).
Proof.
 intros P s S1 J Pay.
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 intro A. destruct A as [db p y z w V|f ds row ss p y j D S0 M|ds ss Q x v p y q D0 B0 D Y].
 - exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (reserved_up d r rs g gf z w B (conj eq_refl J) F Pay V)).
 - rewrite T in S0 |- *. rewrite U.
   refine (lin3h12_route.exitD P r d (f::ds) s (row::ss) p y eq_refl _ M).
   exact (conj C (conj D S0)).
 - rewrite T in D |- *. rewrite U.
   exact (lin3h12_route.frozenD P r (d::ds) (s::ss) Q x v p y (route_drive _ _ _ _ _ _ _ _ _ _ _ C D) Y).
Qed.
Lemma row_transferD d r rs x g gf a p y t b e h v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 routeAtD (Pnx P) (further P x g gf) a p y t b e h v ->
 exists w m,routeAtD P r a p y (lvOf P (rs,sixGap P,Some g,Some gf)::t) b e h w /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split;[exact (transfer_routeD d r rs g gf a p y t b e h v B F D V)|].
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem route_four_detailD d r h G z a p y t b e g v :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w s,routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   routeAtD (dP d) (rowIn d r (h+3)) a p y s b e g w /\ tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transferD d _ _ _ _ _ a p y t b e g v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Theorem route_fourD d r h G z a p y t b e g v :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) h 4 a p y z b e g w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (route_four_detailD _ _ _ _ _ _ _ _ _ _ _ _ _ R H F E V) as (w & s & A & B & T & L).
 exists w. split;[|exact L].
 apply (lin3h12_route.actions_joinD _ _ 3 h 1 _ _ _ _ a p y s _ _ _ _ A).
 exists b,e,g,w. split;[exact B|]. repeat split;reflexivity.
Qed.
Lemma route_oneD d r h z t a p y b e g v :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 routeAtD (Pnx (dP d)) (childClock d r h) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) (thirdDate h) 4 a p y z b e g w /\
    overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exact (route_fourD d r (localDate (S h)) (rowGap d r h) z a p y t b e g v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V).
Qed.
Theorem route_chainD d r h q z t a p y b e g v :
 RegA (dP d) -> (forall i,i<=h+q -> routePaid d r i) ->
 overRow d r h z t ->
 routeActionsD (Pnx (dP d)) (childClock d r) h q a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) (thirdDate h) (4*q) a p y z b e g w /\
    overRow d r (h+q) w v.
Proof.
 intro R. revert h z t a p y. induction q as [|q IH];intros h z t a p y F T V.
 - destruct V as (-> & -> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & y1 & u & W & A).
   destruct (route_oneD d r h z t a p y c j y1 u R (fun i H=>F i ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S h) s u c j y1 (fun i H=>F i ltac:(lia)) L A) as (w & J & B).
   exists w. replace (h+S q) with (S h+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (lin3h12_route.actions_joinD _ _ 4 _ (4*q) _ _ _ _ c j y1 s _ _ _ _ Y).
   replace (thirdDate h+4) with (thirdDate (S h)) by (unfold thirdDate;lia). exact J.
Qed.
End lin3h50_lift.

Module lin3h53_stack.
Import Znumtheory Zpow_facts lin3h12_route lin3e41_tow lin3e20_zone lin3e42_fast lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready
 lin3e565_seed lin3h50_bridge lin3h50_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition rowsT := list (ldat*Z*nat).
Definition botP (l:rowsT) (P0:nat) : nat := match l with [] => P0 | (d,_,_)::_ => dP d end.
Definition botF (l:rowsT) (f0:nat->Z) : nat->Z := match l with [] => f0 | (d,r,_)::_ => rowIn d r end.
Definition botU (l:rowsT) (u0:nat) : nat := match l with [] => u0 | (_,_,h)::_ => thirdDate h end.
Fixpoint cnt (l:rowsT) (q:nat) : nat := match l with [] => q | _::l' => 4*cnt l' q end.
Fixpoint linked (l:rowsT) (P0:nat) (f0:nat->Z) (u0 q:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' => RegA (dP d) /\ (forall i, i<=h+cnt l' q -> routePaid d r i) /\ botP l' P0=Pnx (dP d) /\
    (forall i, i<cnt l' q -> botF l' f0 (botU l' u0+i)=childClock d r (h+i)) /\ linked l' P0 f0 u0 q
 end.
Fixpoint stackOver (l:rowsT) (z t:list lev) : Prop :=
 match l with
 | [] => z=t
 | (d,r,h)::l' => exists y, overRow d r h z y /\ stackOver l' y t
 end.
Fixpoint moved (l:rowsT) (q:nat) : rowsT :=
 match l with [] => [] | (d,r,h)::l' => (d,r,h+cnt l' q)::moved l' q end.
Lemma actions_shiftD P f f' k : forall u u' a s g z b e h w,
 (forall i, i<k -> f (u+i)=f' (u'+i)) ->
 routeActionsD P f u k a s g z b e h w -> routeActionsD P f' u' k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u u' a s g z b e h w E T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 pose proof (E 0 ltac:(lia)) as E0. rewrite !Nat.add_0_r in E0. rewrite <-E0. split;[exact St|].
 apply (IH (S u));[|exact T]. intros i Hi. pose proof (E (S i) ltac:(lia)) as Ei.
 replace (S u+i) with (u+S i) by lia. replace (S u'+i) with (u'+S i) by lia. exact Ei.
Qed.
Theorem stack_chainD (l:rowsT) : forall P0 f0 u0 q z t a p y b e g v,
 linked l P0 f0 u0 q -> stackOver l z t -> routeActionsD P0 f0 u0 q a p y t b e g v ->
 exists w, routeActionsD (botP l P0) (botF l f0) (botU l u0) (cnt l q) a p y z b e g w /\ stackOver (moved l q) w v.
Proof.
 induction l as [|[[d r] h] l IH];intros P0 f0 u0 q z t a p y b e g v Lk St T.
 - cbn in St. subst z. exists v. split;[exact T|reflexivity].
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   destruct (IH P0 f0 u0 q y0 t a p y b e g v Lk St T) as (w1 & A & St1).
   rewrite EP in A.
   pose proof (actions_shiftD _ _ (childClock d r) _ _ h _ _ _ _ _ _ _ _ Ein A) as A'.
   destruct (route_chainD d r h (cnt l q) z y0 a p y b e g w1 RA Pay O A') as (w & B & O').
   exists w. split;[exact B|]. exists w1. exact (conj O' St1).
Qed.
Lemma cnt_len (l:rowsT) q : cnt l q=4^length l*q.
Proof. induction l as [|x l IH];cbn [cnt length];[cbn;lia|]. rewrite IH,Nat.pow_succ_r'. lia. Qed.
Import lin3h12_route lin3h30_ladder lin3h22_values.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma rect_paidN e W x U K m : lin3x17_row.rowRect e W x U K -> 8+4*m<=U -> 4+2*m<=K ->
 forall i, i<=m -> routePaid e (x 0) i.
Proof. intros R HU HK i Hi. exact (lin3ex6u_c_h50_bridge.rect_paid e W x U K R i ltac:(lia) ltac:(lia)). Qed.
End lin3h53_stack.

Module lin3h52_entry.
Import Znumtheory Zpow_facts lin3e41_tow lin3e34_tr lin3e525_tick lin3h41_mass lin3e583_block lin3e570_row lin3e570_slots lin3e570_lift lin3e570_block
 lin3e570_ready lin3e569_track lin3e530_ledger lin3e566_core lin3e551_read lin3e552_start lin3e558_quiet lin3e544_head lin3h50_bridge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma half_odd m : ((2*m+1)/2=m)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 m 1);lia. Qed.
Lemma half_even m : ((2*m)/2=m)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 m 0);lia. Qed.
Import lin3h30_ladder lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Closed.
Variable d : ldat.
Variable r : Z.
Hypothesis L : 2<=dlam d.
Local Notation P := (dP d).
Local Notation f := (rowIn d r).
Local Notation Rl := (rowList d r).
Lemma list_odd h m : h=(2*m+1)%nat -> newL P (f h) (Rl h)=Rl (S h) /\ lastPaid P (f h) (Rl h)=rowPrice d r h.
Proof.
 intro E. split;[|exact (proj1 (price_position d r h L))].
 unfold rowIn,rowList. replace (h/2)%nat with m by (subst h;symmetry;apply half_odd).
 replace (S h/2)%nat with (S m) by (subst h;replace (S (2*m+1)) with (2*S m)%nat by lia;symmetry;apply half_even).
 apply rewrite_ledger;[exact L|lia].
Qed.
Lemma list_even h m : h=(2*m)%nat -> (1<=m)%nat ->
 removelast (newL P (f h) (Rl h))=Rl (S h) /\ lastPaid P (f h) (Rl h)=rowPrice d r h.
Proof.
 intros E M. split;[|exact (proj1 (price_position d r h L))].
 unfold rowIn,rowList. replace (h/2)%nat with m by (subst h;symmetry;apply half_even).
 replace (S h/2)%nat with m by (subst h;replace (S (2*m)) with (2*m+1)%nat by lia;symmetry;apply half_odd).
 apply drop_ledger;[exact L|lia].
Qed.
Theorem row_closed (x:nat->Z) u m G : u=(2*m)%nat ->
 x (S u)=f (S u) -> x (S (S u))=f (S (S u)) -> x (S (S (S u)))=f (S (S (S u))) ->
 x (S (S (S (S u))))=f (S (S (S (S u)))) ->
 qrowR d x u (Rl (S u)) G=(Rl (S (S (S (S u)))),sixGap P,Some (feeAt d r (S u)),Some (savedAt d r (S u) G)) /\
 crsR d x u (Rl (S u)) G=Rl (S (S (S (S (S u))))) /\
 cGR d x u (Rl (S u)) G=keptAt d r (S u) /\
 cvR d x u (Rl (S u)) G=sentAt d r (S u) G.
Proof.
 intros E X1 X2 X3 X4.
 destruct (list_odd (S u) m ltac:(lia)) as [A1 P1].
 destruct (list_even (S (S u)) (S m) ltac:(lia) ltac:(lia)) as [A2 P2].
 destruct (list_odd (S (S (S u))) (S m) ltac:(lia)) as [A3 P3].
 destruct (list_even (S (S (S (S u)))) (S (S m)) ltac:(lia) ltac:(lia)) as [A4 P4].
 assert (Q:qrowR d x u (Rl (S u)) G=(Rl (S (S (S (S u)))),sixGap P,Some (feeAt d r (S u)),Some (savedAt d r (S u) G))).
 { unfold qrowR. cbv zeta. rewrite X1,X2,X3,A1,P1,A2,P2,A3,P3. reflexivity. }
 split;[exact Q|].
 unfold crsR,cGR,cvR. rewrite Q,X4,A4,P4.
 replace (S (S (S (S u)))) with (S u+3)%nat by lia.
 split;[replace (S (S u+3)) with (S (S (S (S (S u))))) by lia;reflexivity|]. split;reflexivity.
Qed.
End Closed.
Section Rect.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : lin3x17_row.rowRect e W x U K.
Local Notation P := (dP e).
Local Notation r := (x 0%nat).
Local Notation Rl := (rowList e r).
Lemma rect_lam : 2<=dlam e.
Proof. destruct R as (_ & _ & _ & Hl & _). lia. Qed.
Theorem rect_closed u m G : u=(2*m)%nat -> (u+4<=U)%nat ->
 qrowR e x u (Rl (S u)) G=(Rl (S (S (S (S u)))),sixGap P,Some (feeAt e r (S u)),Some (savedAt e r (S u) G)) /\
 crsR e x u (Rl (S u)) G=Rl (S (S (S (S (S u))))) /\
 cGR e x u (Rl (S u)) G=keptAt e r (S u) /\
 cvR e x u (Rl (S u)) G=sentAt e r (S u) G.
Proof.
 intros E H. apply (row_closed e r rect_lam x u m G E);apply (lin3ex6u_c_h50_bridge.rect_input e W x U K R);lia.
Qed.
Theorem stt_closed n : forall u m G, u=(2*m)%nat -> (u+4*n<=U)%nat ->
 sttR e x n u (Rl (S u)) G=
  ((u+4*n)%nat,Rl (S (u+4*n)),match n with O=>G | S n'=>keptAt e r (S (u+4*n')) end).
Proof.
 induction n as [|n IH];intros u m G E H.
 - cbn [sttR]. replace (u+4*0)%nat with u by lia. reflexivity.
 - cbn [sttR]. destruct (rect_closed u m G E ltac:(lia)) as (_ & C1 & C2 & _). rewrite C1,C2.
   rewrite (IH (S (S (S (S u)))) (S (S m)) (keptAt e r (S u)) ltac:(lia) ltac:(lia)).
   replace (S (S (S (S u)))+4*n)%nat with (u+4*S n)%nat by lia.
   destruct n as [|n'].
   + replace (u+4*0)%nat with u by lia. reflexivity.
   + replace (S (S (S (S u)))+4*n')%nat with (u+4*S n')%nat by lia. reflexivity.
Qed.
Theorem xin_closed n u m G : u=(2*m)%nat -> (u+4*n+8<=U)%nat ->
 xinR e x u (Rl (S u)) G n=sentAt e r (S (u+4*n+4)) (keptAt e r (S (u+4*n))).
Proof.
 intros E H. unfold xinR. rewrite (stt_closed n u m G E ltac:(lia)).
 set (G1:=match n with O=>G | S n'=>keptAt e r (S (u+4*n')) end).
 destruct (rect_closed (u+4*n) (m+2*n) G1 ltac:(lia) ltac:(lia)) as (_ & C1 & C2 & _). rewrite C1,C2.
 destruct (rect_closed (S (S (S (S (u+4*n))))) (m+2*n+2) (keptAt e r (S (u+4*n))) ltac:(lia) ltac:(lia)) as (_ & _ & _ & C4).
 rewrite C4. replace (S (S (S (S (u+4*n))))) with (u+4*n+4)%nat by lia. reflexivity.
Qed.
Theorem xin_clock h n G : (16+4*(h+n)<=U)%nat -> (6+2*(h+n)<=K)%nat ->
 xinR e x (4+4*h) (Rl (localDate h)) G n=childClock e r (h+n).
Proof.
 intros HU HK.
 replace (localDate h) with (S (4+4*h)) by (unfold localDate;lia).
 rewrite (xin_closed n (4+4*h) (2+2*h) G ltac:(lia) ltac:(lia)).
 replace (S (4+4*h+4*n)) with (localDate (h+n)) by (unfold localDate;lia).
 replace (S (4+4*h+4*n+4)) with (localDate (S (h+n))) by (unfold localDate;lia).
 rewrite (kept_gap e r (h+n) rect_lam).
 apply route_sent;[exact (proj1 (proj2 R))|].
 intros i Hi. apply (lin3ex6u_c_h50_bridge.rect_paid e W x U K R);lia.
Qed.
Theorem rect_slots h m G t : h=(2*m+1)%nat -> (h<=U)%nat -> (m<=K)%nat -> B0of P (dM e)<=Z.of_N G ->
 emptySlots e r h G (lvOf P (Rl h,G,None,None)::t) t.
Proof.
 intros E HU HK B.
 assert (Hm:(h/2=m)%nat) by (subst h;apply half_odd).
 assert (Len:length (Rl h)=m) by (rewrite lin3ex6u_c_h50_bridge.list_length;exact Hm).
 split;[|split;[rewrite visible_row,Len,Hm;reflexivity|reflexivity]].
 split;[split|].
 - exists (Rl h),G,(@None N),(@None N),t. split;[reflexivity|].
   split;[exact (proj1 (budget_solid e (rowIn e r h) (Rl h) (proj1 (lin3ex6u_c_h50_bridge.rect_fund e W x U K R h HU ltac:(lia)))))|].
   split;[rewrite Len;unfold rowList;rewrite Hm;reflexivity|].
   rewrite Len. cbn [spare]. lia.
 - unfold exactCount. rewrite visible_row,Len. cbn [spare]. lia.
 - unfold stocked,pocket. rewrite visible_row. exact B.
Qed.
End Rect.
End lin3h52_entry.

Module lin3i27_rect.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3e9_inv lin3e34_tr lin3e525_tick lin3e302_pure lin3e38_lvl lin3e15_ucls
 lin3h32_line lin3e581_range lin3e267_class lin3e270_range lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Section Chain.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Definition rowT (j:nat) : lin3e41_tow.ldat :=
 match j with 0%nat => descriptor ka i0 cl h0 kc0 jc0 kk0 | S j' => towerD ka (S (i0+j')) (fa j') (fb j') (fw j') end.
Fixpoint WT (j:nat) : Z :=
 match j with 0%nat => W0
 | S j' => factor (dP (rowT j')) (dlam (rowT j'))*(cfL (dlam (rowT j')) 4 1*WT j') end.
Fixpoint XT (j:nat) : nat->Z :=
 match j with 0%nat => x0 | S j' => childClock (rowT j') (XT j' 0%nat) end.
Lemma row_shape j : exists c h a b w, rowT j=descriptor ka (i0+j) c h a b w.
Proof.
 destruct j as [|j].
 - rewrite Nat.add_0_r. exists cl,h0,kc0,jc0,kk0. reflexivity.
 - rewrite Nat.add_succ_r. unfold rowT,towerD. do 5 eexists. reflexivity.
Qed.
Definition stepOK (j:nat) : Prop :=
 (Kf (S j)<=Uf (S j))%nat /\ (4<=Uf (S j))%nat /\ (1<=Kf (S j))%nat /\
 (16+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat /\ 1<=Bf (S j) /\
 8192*dlam (rowT j)^8*(1*cfL (dlam (rowT (S j))) (Uf (S j)) (Kf (S j)))<=Bf j /\
 8192*dlam (rowT j)^8*(Bf (S j)*cfL (dlam (rowT (S j))) 4 1)<=Bf j.
End Chain.
End lin3i27_rect.

Module lin3ex6_clear.
Import Znumtheory lin3e93_sweep lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e508_dist.
Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Definition wave ka B := (87+30*p4 ka)*B.
Definition fits (i t r:nat) (B:Z) : Prop :=
 (12<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ 1048576*Z.of_nat r<=p4 t /\ 1048576*powZ 10 i<=p4 t.
Definition signs (a d g:Z) : Prop := (1<=a<=16 /\ 0<=d<=88 /\ 1<=g<=16) \/ (-10<=a<= -1 /\ -44<=d<=0 /\ -2<=g<= -1).
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-quad_plus. f_equal. lia. Qed.
Lemma mZ_p4 j : mZ j=p4 (S j).
Proof. unfold mZ. rewrite p4_eq. reflexivity. Qed.
Lemma ten_nine i : exists z, powZ 10 i=9*z+1.
Proof.
 induction i as [|i [z E]];[exists 0;reflexivity|]. rewrite powZ_S,E. exists (10*z+1). ring.
Qed.
Lemma ten_pos i : 1<=powZ 10 i.
Proof. pose proof (powZ_pos 10 i ltac:(lia)). lia. Qed.
Lemma gap_core N C q m low b : 0<N -> 9*N+C=q*m -> ~(9|C) -> -q<C -> C<=low -> 9*b+low<=q -> 0<q -> b<=N.
Proof.
 intros N0 E D Cl Cu Q Q0.
 assert (M:m<>0).
 { intros ->. apply D. exists (-N). lia. }
 assert (1<=m) by nia. nia.
Qed.
Lemma scaled lo hi a x : lo<=a<=hi -> 0<=x -> lo*x<=a*x<=hi*x.
Proof. intros [A B] X. split;apply Z.mul_le_mono_nonneg_r;assumption. Qed.
Theorem far_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> signs a d g -> ~(3|a) -> (t<=S j)%nat -> (j<=ka+r)%nat ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK (Tr & B1 & [b Eb] & Br & Rt & It) Sg A3 J1 J2 n H. unfold wave in *. rewrite mZ_p4 in *.
 pose proof (target_value ka i K) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. rewrite <-p4_eq in TV.
 destruct (ten_nine i) as [z Z0]. pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *.
 assert (ND:forall w, ~(9 | a*(3880*tau-40)+9*d+9*w)).
 { intros w [y Y]. apply A3. rewrite Z0 in Y. exists (a-(y-d-w-3880*z*a-426*a)). lia. }
 set (N:=n*p4 (S j)-(a*target ka i+d+g*((87+30*p4 ka)*B))) in *.
 assert (N0:0<N) by (unfold N;clear - H;lia).
 enough (E:4*Z.of_nat j+4<=N) by (unfold N in E;clear - E;lia).
 assert (Ra:-10<=a<=16 /\ -2<=g<=16) by (unfold signs in Sg;clear - Sg;lia).
 assert (Sat:-10*tau<=a*tau<=16*tau) by (apply scaled;[exact (proj1 Ra)|clear - T1;lia]).
 assert (SgB:-2*B<=g*B<=16*B) by (apply scaled;[exact (proj2 Ra)|clear - B1;lia]).
 assert (Pos:(a<0 /\ -44<=d<=0 /\ g<0) \/ (0<a /\ 0<=d<=88 /\ 0<g)) by (unfold signs in Sg;clear - Sg;lia).
 assert (Pt:(a<0 /\ a*tau<= -tau /\ -44<=d<=0 /\ g*B<= -B) \/ (0<a /\ tau<=a*tau /\ 0<=d<=88 /\ B<=g*B)).
 { destruct Pos as [(A1 & A2 & A4)|(A1 & A2 & A4)];[left|right].
   - pose proof (scaled (-10) (-1) a tau ltac:(clear - Ra A1;lia) ltac:(clear - T1;lia)) as X1. pose proof (scaled (-2) (-1) g B ltac:(clear - Ra A4;lia) ltac:(clear - B1;lia)) as X2. clear - X1 X2 A1 A2. lia.
   - pose proof (scaled 1 16 a tau ltac:(clear - Ra A1;lia) ltac:(clear - T1;lia)) as X1. pose proof (scaled 1 16 g B ltac:(clear - Ra A4;lia) ltac:(clear - B1;lia)) as X2. clear - X1 X2 A1 A2. lia. }
 destruct (le_dec (S j) (2*r)) as [R|R].
 - set (q:=p4 t) in *.
   pose proof (p4_split t ka TK) as Eu. pose proof (p4_split t (S j) J1) as Ev. fold q in Eu,Ev.
   set (u:=p4 (ka-t)) in *. set (v:=p4 (S j-t)) in *.
   apply (gap_core N (a*(3880*tau-40)+9*d+9*0) q (9*n*v-19200*a*tau*u-9*g*(87+30*p4 ka)*b) (62080*tau+792)).
   + exact N0.
   + unfold N. rewrite Ev,Eb.
     transitivity (9*n*(q*v)-a*(9*target ka i+40)+3880*a*tau-9*(g*((87+30*p4 ka)*(b*q))));[ring|]. rewrite TV.
     replace (tau*(19200*p4 ka+3880)) with (19200*tau*(q*u)+3880*tau) by (rewrite <-Eu;ring). ring.
   + apply ND.
   + clear - Sat It Rt Tr Pt Ra T1. lia.
   + clear - Sat It Rt Tr Pt Ra T1. lia.
   + clear - It Rt R T1 Tr. lia.
   + clear - It T1. lia.
 - set (e:=Nat.min (S j) ka).
   assert (Ee:(r<=e /\ e<=S j /\ e<=ka /\ S j<=2*e+1)%nat) by (unfold e;lia).
   set (q:=p4 e) in *.
   pose proof (p4_split e ka ltac:(lia)) as Eu. pose proof (p4_split e (S j) ltac:(lia)) as Ev. fold q in Eu,Ev.
   set (u:=p4 (ka-e)) in *. set (v:=p4 (S j-e)) in *.
   pose proof (quad_le r e ltac:(lia)) as Q1. pose proof (quad_le t e ltac:(lia)) as Q2. fold q in Q1,Q2.
   pose proof (lin3e510_spans.scale_bound e ltac:(lia)) as Q3. fold q in Q3.
   apply (gap_core N (a*(3880*tau-40)+9*d+9*(87*g*B)) q (9*n*v-19200*a*tau*u-270*g*u*B) (62080*tau+792+12528*B)).
   + exact N0.
   + unfold N. rewrite Ev.
     transitivity (9*n*(q*v)-a*(9*target ka i+40)+3880*a*tau-270*(p4 ka*(g*B)));[ring|]. rewrite TV.
     replace (tau*(19200*p4 ka+3880)) with (19200*tau*(q*u)+3880*tau) by (rewrite <-Eu;ring). rewrite Eu. ring.
   + apply ND.
   + clear - Sat SgB It Rt Tr Pt Ra T1 Q1 Q2 Br B1. lia.
   + clear - Sat SgB It Rt Tr Pt Ra T1 Q1 Q2 Br B1. lia.
   + clear - It Rt Q1 Q2 Q3 T1 Br B1 Ee. lia.
   + clear - It T1 Q2. lia.
Qed.
Lemma low_part ka i t r B a d g j : fits i t r B -> (S j<=t)%nat ->
 clearance (a*target ka i+d) j -> clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros (Tr & B1 & [b Eb] & _) J C n H.
 assert (E:exists z,g*wave ka B=z*mZ j).
 { exists (g*(87+30*p4 ka)*b*p4 (t-S j)). unfold wave. rewrite Eb,mZ_p4,(p4_split (S j) t J). ring. }
 destruct E as [z E]. rewrite E in *. specialize (C (n-z)). rewrite Z.mul_sub_distr_r in C. lia.
Qed.
Theorem own_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> signs a d g -> ~(3|a) -> (j<=ka+r)%nat ->
 ((S j<=t)%nat -> clearance (a*target ka i+d) j) ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK F S0 A J L. destruct (le_dec (S j) t) as [X|X].
 - exact (low_part ka i t r B a d g j F X (L X)).
 - exact (far_clear ka i t r B a d g j K TK F S0 A ltac:(lia) J).
Qed.
End lin3ex6_clear.

Module lin3ex6_row.
Import Zpow_facts lin3e35_mwin lin3k_phi lin3e23_seq lin3e35_kap lin3e35_hcr lin3e9_unit lin3b1_jump lin3s7_blk lin3e93_sweep lin3e41_tow
 lin3h30_ladder lin3e9_inv lin3e27_geo lin3h22_values lin3e38_sz lin3e15_ucls lin3e39_ncfz lin3h32_line lin3e229_hit lin3e267_law Znumtheory
 lin3h41_class lin3ex6_clear lin3e40_reg lin3e580_sound lin3e581_range lin3e581_paid lin3r20_jumpc lin3e15_cross lin3e40_w3 lin3e40_x lin3e40_w4
 lin3e38_lvl lin3e39_inst lin3e508_dist lin3e267_class lin3e269_low lin3e269_middle lin3e269_high lin3e269_suffix lin3e270_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Definition waved ka i h M B := (mZ h | M+(lamT (S i)-1)*wave ka B).
Local Opaque PL AP target mZ LpN.
Lemma room_level ka t r : (6<=ka)%nat -> (t<=ka)%nat -> 1048576*Z.of_nat r<=p4 t -> (12<=t<=r)%nat ->
 (2*S (ka+r+1)<=PbK ka)%nat /\ (ka+r+1<=PL ka 2)%nat /\ (3*(ka+r)+3<=PL ka 2)%nat.
Proof.
 intros K T R H. pose proof (P3_u ka ltac:(lia)) as P. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in P,L.
 pose proof (quad_le t ka T) as Q. pose proof (lin3e510_spans.scale_bound ka K) as S0. unfold PbK,P0K. lia.
Qed.
Lemma word_from X j0 n : (j0<=n)%nat -> (exists s,okGS (lowW X j0)=Some (LpN j0,s) /\ strong (lowW X j0) s) ->
 (forall j,(j0<j<=n)%nat -> clearance (Z.of_N X) j) -> exists s,okGS (lowW X n)=Some (LpN n,s) /\ strong (lowW X n) s.
Proof.
 intros L Base C. induction L as [|n L IH];[exact Base|].
 destruct (IH ltac:(intros;apply C;lia)) as (s & E & Q).
 pose proof (clear_low X (S n) (C (S n) ltac:(lia))) as H. pose proof (NF_lowW X (S n)) as G.
 replace (LpN n) with (LpN (length (lowW X n))) in E by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
 cbn [lowW] in H,G |- *. pose proof (Forall_inv G) as G1. cbv beta in G1.
 destruct (safe_prepend _ (lowW X n) s G1 H E Q) as (u & U & V). exists u. split;[|exact V].
 rewrite U. cbn [length]. rewrite lin3r20_jumpc.lowW_length. reflexivity.
Qed.
Lemma word_none X : exists s,okGS (lowW X 0)=Some (LpN 0,s) /\ strong (lowW X 0) s.
Proof. exists 0%N. split;[reflexivity|vm_compute;discriminate]. Qed.
Lemma second_clear ka a d j : (6<=ka)%nat -> (a=1 /\ d=16 \/ shape a d) -> (6<=j)%nat -> (S j<=ka)%nat -> clearance (a*target ka 2+d) j.
Proof.
 intros K W J L n H.
 assert (Sa:1<=a<=16 /\ 0<=d<=80 /\ ~(3|a)).
 { assert (N3:forall y,(y=1\/y=4\/y=16) -> ~(3|y)) by (intros y Y [q Q];lia). unfold shape in W.
   destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];(split;[lia|split;[lia|apply N3;lia]]). }
 destruct (le_dec j 100) as [J1|J1].
 - destruct (lin3e581_low.target_tail ka 2 K (le_n _)) as [q [r [E R]]].
   assert (R2:exists z,target ka 2=4096*z+3512).
   { pose proof (target_value ka 2 ltac:(lia)) as TV. destruct (powZ_div 4 ka 6 K) as [b B0]. change (powZ 4 6) with 4096 in B0. change (powZ 10 2) with 100 in TV.
     exists ((target ka 2-3512)/4096). lia. }
   destruct R2 as [z Z0]. destruct (width_div 5 j ltac:(lia)) as [k E5]. change (mZ 5) with 4096 in E5. rewrite Z0,E5,Z.mul_assoc in H |- *.
   unfold shape in W. destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];(clear - E H J1 R Z0; lia).
 - pose proof (target_value ka 2 ltac:(lia)) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. change (powZ 10 2) with 100 in TV. rewrite <-p4_eq in TV.
   rewrite mZ_p4 in *. pose proof (p4_split (S j) ka L) as E. set (q:=p4 (S j)) in *. set (u:=p4 (ka-S j)) in *.
   pose proof (lin3e510_spans.scale_bound (S j) ltac:(lia)) as Q1. pose proof (quad_le 20 (S j) ltac:(lia)) as Q2. change (p4 20) with 1099511627776 in Q2. fold q in Q1,Q2.
   destruct Sa as (A1 & D1 & N3).
   enough (X:4*Z.of_nat j+4<=n*q-(a*target ka 2+d)) by (clear - X;lia).
   apply (gap_core (n*q-(a*target ka 2+d)) (a*387960+9*d) q (9*n-1920000*a*u) 6300000).
   + clear - H. lia.
   + transitivity (9*n*q-a*(9*target ka 2+40)+a*388000);[ring|]. rewrite TV,E. ring.
   + intros [y Y]. apply N3. exists (a-(y-d-43106*a)). lia.
   + clear - A1 D1 Q2. lia.
   + clear - A1 D1. lia.
   + clear - Q1 Q2 A1 D1. lia.
   + clear - Q2. lia.
Qed.
Lemma class_of ka i h B M v : (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> waved ka i h M B -> vL (lamT (S i)) (kapT ka (S i)) v=M ->
 (mZ h | v-residue ka h i+wave ka B).
Proof.
 intros K H1 W E.
 assert (HR:(kapT ka (S i)+(lamT (S i)-1)*residue ka h i) mod mZ h=0).
 { unfold residue. apply lin3e39_inst.res_modc;[apply mZ_pos|]. exact (lin3e39_inst.res_tower ka h (S i) K H1). }
 apply Z.mod_divide in HR;[|pose proof (mZ_pos h);lia].
 pose proof (Z.divide_sub_r _ _ _ W HR) as D. unfold vL in E. rewrite <-E in D.
 apply (Gauss _ (lamT (S i)-1)).
 - destruct D as [q Q]. exists q. rewrite <-Q. clear. generalize (lamT (S i)),(kapT ka (S i)),(residue ka h i),(wave ka B). intros. ring.
 - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|].
   apply (rel_prime_div (15*(lamT (S i)-1)) 4);[|apply Z.divide_factor_r].
   apply rel_prime_sym. exact (tower_coprime (S i)).
Qed.
Lemma lowW_low a b k : (b<4)%N -> lowW (4*a+b) k=lowW (4*a) k.
Proof.
 intro H. induction k as [|k IH];[reflexivity|]. cbn [lowW]. rewrite IH. do 2 f_equal.
 rewrite Nat2N.inj_succ,N.pow_succ_r',<-!N.Div0.div_div. do 2 f_equal.
 rewrite (N.mul_comm 4 a),N.div_mul,N.div_add_l,(N.div_small b 4 H) by lia. lia.
Qed.
Lemma lowW_quot x y k : (x/4=y/4)%N -> lowW x k=lowW y k.
Proof.
 intro H. rewrite (N.div_mod x 4),(N.div_mod y 4) by lia. rewrite H. rewrite !lowW_low by (apply N.mod_lt;lia). reflexivity.
Qed.
Lemma swap_end z k v w l s : lin3e503_base.more (okGS v) (okGS w) -> okGS (lowW z k++v)=Some (l,s) -> exists m u,okGS (lowW z k++w)=Some (m,u) /\ (s<=u)%N.
Proof.
 intros H E. pose proof (lin3e503_price.base_split z 0 k) as L. cbn [lowW Nat.add] in L. rewrite app_nil_r in L. rewrite L in *.
 pose proof (lin3e503_base.follows z 0 k v w H) as Q. rewrite E in Q. destruct (okGS (lin3e503_price.above_base z 0 k++w)) as [[m u]|];[|contradiction].
 exists m,u. split;[reflexivity|exact (proj2 Q)].
Qed.
Lemma strong_room Y n s : strong (lowW Y n) s -> (4^N.of_nat (S n)<=3*s+Y+4*N.of_nat n+4)%N.
Proof.
 unfold strong. rewrite lin3r20_jumpc.lowW_length. intro H. pose proof (Tv_lowW Y n) as T.
 pose proof (N.Div0.mod_le Y (4^N.of_nat (S n))). lia.
Qed.
Section Own.
Variables ka i t r : nat.
Variable B : Z.
Hypothesis K : (6<=ka)%nat.
Hypothesis I0 : (2<=i)%nat.
Hypothesis TK : (t<=ka)%nat.
Hypothesis F : fits i t r B.
Hypothesis Ti : (2*i+10<=t)%nat.
Let h := (ka+r-1)%nat.
Let P := sizeAt ka i.
Lemma tr : (12<=t<=r)%nat. Proof. exact (proj1 F). Qed.
Lemma sh : S h=(ka+r)%nat. Proof. pose proof tr. unfold h. lia. Qed.
Lemma h_big : (2*S h<=PbK ka)%nat /\ (h<=PL ka 2)%nat /\ (2*h+h+2<=P)%nat /\ (6<=h)%nat.
Proof.
 pose proof tr as Tr. destruct F as (_ & _ & _ & _ & Rt & _). destruct (room_level ka t r K TK Rt Tr) as (X & Y & Z0).
 pose proof (sizes_grow ka i) as G. unfold P,sizeAt,h. lia.
Qed.
Lemma wave_pos : 0<wave ka B.
Proof. destruct F as (_ & B1 & _). unfold wave. pose proof (quad_pos ka). apply Z.mul_pos_pos;lia. Qed.
Lemma wave_div n : (n<=t)%nat -> (p4 n | wave ka B).
Proof.
 intro N. destruct F as (_ & _ & D & _). unfold wave. apply Z.divide_mul_r. apply (Z.divide_trans _ (p4 t));[|exact D].
 rewrite (p4_split n t N). apply Z.divide_factor_l.
Qed.
Lemma powZ_p4 n : powZ 4 n=p4 n. Proof. rewrite p4_eq. reflexivity. Qed.
Lemma h_size : 4*(8*Z.of_nat P+11)<=p4 h.
Proof.
 pose proof (in_range ka i ltac:(lia)) as (_ & A & _). rewrite powZ_p4 in A. fold P in A.
 pose proof (quad_le (S (span ka i)) h ltac:(unfold span,h;pose proof tr;lia)) as Q. rewrite quad_step in Q. lia.
Qed.
Lemma target_pos : 24<=target ka i.
Proof. exact (proj1 (proj2 (proj2 (in_range ka i ltac:(lia))))). Qed.
Lemma amount_size : 128*(target ka i+wave ka B)+400<=p4 (S h).
Proof.
 pose proof (target_value ka i ltac:(lia)) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. rewrite <-p4_eq in TV.
 rewrite sh,quad_plus. destruct F as (Tr & B1 & _ & Br & Rt & It). pose proof (quad_le t r ltac:(lia)) as Q.
 pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *. unfold wave.
 pose proof (quad_pos ka) as A. set (a:=p4 ka) in *.
 assert (X1:a*(524288*tau+524288*B)<=a*p4 r) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:tau<=a*tau) by (pose proof (Z.mul_le_mono_nonneg_r 1 a tau ltac:(lia) ltac:(lia));lia).
 assert (X3:B<=a*B) by (pose proof (Z.mul_le_mono_nonneg_r 1 a B ltac:(lia) ltac:(lia));lia).
 replace (tau*(19200*a+3880)) with (19200*(a*tau)+3880*tau) in TV by ring.
 replace (a*(524288*tau+524288*B)) with (524288*(a*tau)+524288*(a*B)) in X1 by ring.
 replace ((87+30*a)*B) with (87*B+30*(a*B)) by ring. lia.
Qed.
Lemma own_amount M v : waved ka i h M B -> vL (lamT (S i)) (kapT ka (S i)) v=M ->
 v mod 4=3 /\ exists q, AP P-(v-3)=target ka i+wave ka B+q*mZ h.
Proof.
 intros W E. destruct h_big as (H1 & H2 & _). destruct (class_of ka i h B M v ltac:(lia) H1 W E) as [q Q].
 destruct (small_residue ka h i ltac:(lia) H1 H2) as [w S0]. change (AP (PL ka (S (S i)))) with (AP P) in S0. split.
 - assert (R:residue ka h i mod 4=3) by (unfold residue;rewrite mod_mZ_4;exact (cT_mod4 ka ltac:(lia) _)).
   destruct (wave_div 1 ltac:(pose proof tr;lia)) as [x X]. change (p4 1) with 4 in X.
   assert (Z0:exists y,mZ h=4*y) by (exists (p4 h);rewrite mZ_p4,quad_step;ring). destruct Z0 as [y Y].
   pose proof (Z.div_mod (residue ka h i) 4 ltac:(lia)) as D. rewrite R in D.
   symmetry. apply (Z.mod_unique _ _ (residue ka h i/4-x+q*y));[lia|]. rewrite X in Q. rewrite Y in Q. lia.
 - exists (w-q). rewrite Z.mul_sub_distr_r,<-Q. lia.
Qed.
Let X := Z.to_N (target ka i+wave ka B).
Lemma X_eq : Z.of_N X=target ka i+wave ka B.
Proof. unfold X. rewrite Z2N.id;[reflexivity|]. pose proof target_pos. pose proof wave_pos. lia. Qed.
Lemma X_mod : i=2%nat -> (exists q,X=4096*q+3512)%N.
Proof.
 intro E. pose proof (target_value ka 2 ltac:(lia)) as TV. destruct (powZ_div 4 ka 6 K) as [b B0]. change (powZ 4 6) with 4096 in B0. change (powZ 10 2) with 100 in TV.
 destruct (wave_div 6 ltac:(pose proof tr;lia)) as [w W]. change (p4 6) with 4096 in W. pose proof X_eq as X0. rewrite E,W in X0.
 exists (Z.to_N ((Z.of_N X-3512)/4096)). apply N2Z.inj. rewrite N2Z.inj_add,N2Z.inj_mul.
 assert (Q:Z.of_N X=4096*((Z.of_N X-3512)/4096)+3512) by lia. pose proof (N2Z.is_nonneg X). rewrite Z2N.id by (clear - B0 E H Q TK TV Ti X X0;lia). exact Q.
Qed.
Lemma amount_word a d Y n : (i=2%nat /\ (a=1 /\ d=16) \/ i=2%nat /\ shape a d /\ a<>1 \/ (3<=i)%nat /\ shape a d) ->
 Z.of_N Y=a*target ka i+d+a*wave ka B -> (n<=S h)%nat -> (5<=n)%nat ->
 exists s,okGS (lowW Y n)=Some (LpN n,s) /\ strong (lowW Y n) s.
Proof.
 intros W E N N5.
 assert (A3:signs a d a /\ ~(3|a)).
 { assert (N3:forall y,(y=1\/y=4\/y=16) -> ~(3|y)) by (intros y Z0 [q Q];lia). unfold shape in W. split;[left;(clear - TK Ti W;lia)|apply N3;(clear - TK Ti W;lia)]. }
 destruct A3 as (Sg & A3). pose proof sh as Sh0.
 destruct (le_dec 3 i) as [I3|I3].
 - assert (W':shape a d) by (destruct W as [W|[W|W]];[lia|lia|exact (proj2 W)]).
   apply (word_from Y 0 n ltac:(lia) (word_none Y)). intros j J. rewrite E.
   apply (own_clear ka i t r B a d a j ltac:(lia) TK F Sg A3 ltac:(lia)). intro T. exact (all_clear ka i a d j ltac:(lia) I3 W' ltac:(lia)).
 - assert (E2:i=2%nat) by lia. destruct (X_mod E2) as [q Q]. pose proof X_eq as X0.
   assert (W':a=1 /\ d=16 \/ shape a d) by (destruct W as [W|[W|W]];[left;exact (proj2 W)|right;exact (proj1 (proj2 W))|lia]).
   apply (word_from Y 5 n N5).
   + assert (Yq:Z.of_N Y=a*Z.of_N X+d) by (rewrite X0,E;ring).
     assert (M:exists c,(Y mod 4096=c)%N /\ (c=3528 \/ c=1768 \/ c=1780 \/ c=3024)%N).
     { unfold shape in W. destruct W as [(_ & -> & ->)|[(_ & [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]] & Ne)|W]];[exists 3528%N|(clear - Ne;lia)|exists 1768%N|exists 1780%N|exists 3024%N|(clear - E2 W;lia)];split;try tauto;symmetry.
       - apply (N.mod_unique _ _ q);lia.
       - apply (N.mod_unique _ _ (4*q+3));lia.
       - apply (N.mod_unique _ _ (4*q+3));lia.
       - apply (N.mod_unique _ _ (16*q+13));lia. }
     destruct M as (c & M & Cc). rewrite (lowW_mod Y 5). change (lin3e23_seq.p4 6) with 4096%N. rewrite M.
Local Transparent LpN.
destruct Cc as [-> | [-> | [-> | ->]]].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
   + intros j J. rewrite E. apply (own_clear ka i t r B a d a j ltac:(clear - E2 K;lia) TK F Sg A3 ltac:(clear - E2 J N Q Sh0 TK Ti W X h;lia)). intro T. rewrite E2. exact (second_clear ka a d j K W' ltac:(lia) ltac:(lia)).
Qed.
Lemma nat_size : (4*(8*N.of_nat P+11)<=4^N.of_nat h /\ 128*X+400<=4^N.of_nat (S h))%N.
Proof.
 pose proof h_size as A. pose proof amount_size as D. pose proof X_eq as E. rewrite <-E in D.
 split;apply N2Z.inj_le;rewrite lin3e481_width.radix_Z;lia.
Qed.
Lemma X_sixteen : (X mod 4=0 /\ (X/4) mod 4=2)%N.
Proof.
 destruct (le_dec 3 i) as [I3|I3].
 - destruct (target_suffix ka i I3) as [q Q]. destruct (wave_div 3 ltac:(pose proof tr;lia)) as [w W]. change (p4 3) with 64 in W.
   pose proof X_eq as E. rewrite Q,W in E. assert (Q0:0<=q+w) by lia.
   assert (X=64*Z.to_N (q+w)+24)%N by lia. split;[symmetry;apply (N.mod_unique _ _ (16*Z.to_N (q+w)+6));lia|].
   replace (X/4)%N with (16*Z.to_N (q+w)+6)%N by (apply (N.div_unique _ _ _ 0);lia).
   symmetry. apply (N.mod_unique _ _ (4*Z.to_N (q+w)+1));lia.
 - destruct (X_mod ltac:(lia)) as [q Q]. split;[symmetry;apply (N.mod_unique _ _ (1024*q+878));lia|].
   replace (X/4)%N with (1024*q+878)%N by (apply (N.div_unique _ _ _ 0);lia). symmetry. apply (N.mod_unique _ _ (256*q+219));lia.
Qed.
Variables (M v:Z).
Hypothesis W : waved ka i h M B.
Hypothesis E : vL (lamT (S i)) (kapT ka (S i)) v=M.
Let c := v mod mZ h.
Lemma c_three : c mod 4=3.
Proof. unfold c. rewrite mod_mZ_4. exact (proj1 (own_amount M v W E)). Qed.
Lemma c_amount : exists q,AP P-(c-3)=target ka i+wave ka B+q*mZ h.
Proof.
 destruct (proj2 (own_amount M v W E)) as [q Q]. pose proof (Z.div_mod v (mZ h) ltac:(pose proof (mZ_pos h);lia)) as D. fold c in D.
 exists (q+v/mZ h). rewrite Z.mul_add_distr_r,(Z.mul_comm (v/mZ h)). lia.
Qed.
Lemma land_high : (3<=i)%nat -> WokG (AP P) ucb3 P h c=true.
Proof.
 intro I3. destruct h_big as (_ & _ & H3 & H5). destruct nat_size as (S1 & S2). destruct X_sixteen as (R0 & R1). pose proof c_three as C3. destruct c_amount as [q Q].
 assert (T:WokG (AP P) ucb3 P h c=WokG (Z.of_N X) ucb3 P h 3).
 { unfold WokG. rewrite C3. change (3 mod 4) with 3. replace (AP P+uD ucb3-(c-3)) with (Z.of_N X+uD ucb3-(3-3)+q*mZ h) by (rewrite X_eq;(clear - P Q c h; lia)).
   rewrite Z_mod_plus_full. reflexivity. }
 rewrite T. pose proof (lin3s7_blk.pow4_S h) as Pw.
 destruct (amount_word 1 0 X h ltac:(right;right;split;[exact I3|left;split;reflexivity]) ltac:(rewrite X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (s & A1 & A2).
 destruct (amount_word 4 8 (4*X+8) (S h) ltac:(right;right;split;[exact I3|right;left;split;reflexivity]) ltac:(rewrite N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (u & A3 & A4).
 apply (lin3e270_land.short_word X P h ltac:((clear - H5 h; lia)) H3 ltac:((clear - H3 H5 I3 P Pw S1 S2 TK Ti X h; lia)) ltac:((clear - H3 H5 I3 P Pw S1 S2 TK Ti X h; lia)) R0 R1).
 - exists s. exact (conj A1 (strong_room _ _ _ A2)).
 - exists u. exact (conj A3 (strong_room _ _ _ A4)).
Qed.
Lemma land_four : i=2%nat -> WokG (AP P) ucf3A P h c=true.
Proof.
 intro I2. destruct h_big as (_ & _ & H3 & H5). destruct nat_size as (S1 & S2). pose proof c_three as C3. destruct c_amount as [q Q]. destruct (X_mod I2) as [z Z0].
 pose proof (lin3s7_blk.pow4_S h) as Pw.
 destruct (amount_word 1 16 (X+16) h ltac:(left;split;[exact I2|split;reflexivity]) ltac:(rewrite N2Z.inj_add,X_eq;change (Z.of_N 16) with 16;ring) ltac:(lia) ltac:(lia)) as (s & A1 & A2).
 destruct (amount_word 4 8 (4*X+8) (S h) ltac:(right;left;split;[exact I2|split;[right;left;split;reflexivity|(clear;lia)]]) ltac:(rewrite N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (u & A3 & A4).
 apply strong_room in A2,A4. rewrite (lin3s7_blk.pow4_S (S h)) in A4.
 set (k:=(h-3)%nat). set (y:=((X+16)/64)%N).
 assert (E1:lowW (X+16) h=lowW y k++[lin3k_phi.pA;pD;pB]).
 { replace h with (k+3)%nat by (unfold k;(clear - C3 H5 I2 TK Ti X Z0 c h;lia)). rewrite lowW_app. f_equal. rewrite (lowW_mod _ 3).
   replace ((X+16) mod lin3e23_seq.p4 4)%N with 200%N;[reflexivity|]. change (lin3e23_seq.p4 4) with 256%N. apply (N.mod_unique _ _ (16*z+13));(first [clear - C3 H5 I2 TK Ti X Z0 c h; lia | clear; lia | lia]). }
 assert (E2:lowW (4*X+8) (S h)=lowW y k++[pB;lin3k_phi.pA;pB;pB]).
 { replace (S h) with (k+4)%nat by (unfold k;(clear - C3 H5 I2 TK Ti X Z0 c h;lia)). rewrite lowW_app. f_equal.
   - apply lowW_quot. unfold y. change (4^N.of_nat 4)%N with 256%N. rewrite !N.Div0.div_div. rewrite Z0.
     rewrite <-(N.div_unique (4*(4096*z+3512)+8) (256*4) (16*z+13) 744) by (clear;lia). apply (N.div_unique _ _ _ 200);(clear;lia).
   - rewrite (lowW_mod _ 4). replace ((4*X+8) mod lin3e23_seq.p4 5)%N with 744%N;[reflexivity|]. change (lin3e23_seq.p4 5) with 1024%N. apply (N.mod_unique _ _ (16*z+13));(first [clear - C3 H5 I2 TK Ti X Z0 c h; lia | clear; lia | lia]). }
 rewrite E1 in A1. rewrite E2 in A3.
 destruct (swap_end y k [lin3k_phi.pA;pD;pB] [lin3k_phi.pA;pDp;pB] _ _ ltac:(vm_compute;split;discriminate) A1) as (m & s' & B1 & B2).
 assert (V:Tv (lowW (X+16) h)=(X+16)%N) by (apply lin3e270_words.full_value;[symmetry;apply (N.mod_unique _ _ (1024*z+882));(first [clear - C3 H5 I2 TK Ti X Z0 c h; lia | clear; lia | lia])|(clear - H3 H5 I2 P Pw S1 S2 TK Ti X h; lia)]).
 refine (WokG_word ucf3A P h c (lowW y k) _ _ _ _ ltac:((clear - H3 H5 I2 P TK Ti h; lia)) C3 _ _ _ B1 A3 ltac:((clear - A2 B2 H3 H5 I2 P Pw S1 S2 TK Ti X h; lia)) ltac:((clear - A4 H3 H5 I2 P Pw S1 S2 TK Ti X h; lia)));cbn [ucf3A uvi map unfz].
 - rewrite <-E1,V,C3. change (uD ucf3A) with 16. replace (AP P+16-(c-3)) with (Z.of_N (X+16)+q*mZ h) by (rewrite N2Z.inj_add,X_eq;change (Z.of_N 16) with 16;(clear - H5 I2 P Q TK Ti X Z0 c h;lia)).
   rewrite Z_mod_plus_full,Z.mod_small;[apply N2Z.id|]. rewrite mZ_p4,<-(lin3e481_width.radix_Z (S h)). clear - H3 H5 I2 P Pw S1 S2 TK Ti X h;lia.
 - rewrite <-E1. apply NF_lowW.
 - rewrite <-E1. apply lin3r20_jumpc.lowW_length.
Qed.
Lemma merge_own : lin3e28_merge.mwin false P h h (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 destruct h_big as (_ & H2 & H3 & H5). destruct nat_size as (S1 & S2). destruct c_amount as [q Q]. destruct X_sixteen as (R0 & _).
 pose proof (lin3s7_blk.pow4_S h) as Pw.
 assert (Ex:exists z,12*Z.of_nat P+16+4*c= -Z.of_N (4*X+20)+z*4^Z.of_nat (S (S h))).
 { unfold P,sizeAt in *. rewrite (lin3e38_sz.AP_R _ (regPL ka _ ltac:(clear - K;lia))) in Q. pose proof (pow4_L (PL ka (S (S i)))) as U.
   destruct (window_multiple ka h i ltac:(lia) H2) as [w D]. rewrite D in U.
   assert (M4:4^Z.of_nat (S (S h))=4*mZ h) by (rewrite <-p4_eq,quad_step,mZ_p4;reflexivity).
   exists (2*w-q). rewrite M4,N2Z.inj_add,N2Z.inj_mul,X_eq. replace ((2*w-q)*(4*mZ h)) with (8*(w*mZ h)-4*(q*mZ h)) by ring. change (Z.of_N 4) with 4. change (Z.of_N 20) with 20. (clear - H3 H5 I0 Q TK Ti U X c h; lia). }
 destruct Ex as [z ->]. rewrite Z_mod_plus_full,lin3e270_merge.neg_dm by (first [clear - H3 H5 I0 P Pw R0 S1 S2 TK Ti X h; lia | clear - H5 I0 R0 TK Ti X h; lia | clear - H3 H5 I0 P Pw S1 S2 TK Ti X h; lia | lia]).
 assert (Cs:forall a d,(a=4 /\ d=20 \/ a=16 /\ d=80) -> i=2%nat /\ (a=1 /\ d=16) \/ i=2%nat /\ shape a d /\ a<>1 \/ (3<=i)%nat /\ shape a d).
 { intros a d A. destruct (le_dec 3 i) as [I3|I3];[right;right;split;[exact I3|unfold shape;tauto]|right;left;split;[clear - I0 I3;lia|split;[unfold shape;tauto|clear - A;lia]]]. }
 destruct (amount_word 4 20 (4*X+20) (S h) (Cs _ _ (or_introl (conj eq_refl eq_refl))) ltac:(rewrite N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (s & A1 & _).
 destruct (amount_word 16 80 (4*(4*X+20)) (S h) (Cs _ _ (or_intror (conj eq_refl eq_refl))) ltac:(rewrite !N2Z.inj_mul,N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (u & A2 & _).
 apply (lin3e270_merge.merge_word (4*X+20) P h ltac:((clear - H5 h; lia)) H3 ltac:((clear - H5 P Pw S1 S2 X h; lia)) ltac:((clear - H5 I0 R0 TK Ti X h; lia)) ltac:((clear - H3 H5 I0 P Pw S1 S2 TK Ti X h; lia))).
 - replace (4*X+20)%N with ((X+5)*4)%N by lia. apply N.Div0.mod_mul.
 - eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact A1.
 - eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact A2.
Qed.
Theorem own_okG cl h0 kc jc kk : (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) ->
 let e:=descriptor ka i cl h0 kc jc kk in dlo e<=v<=dM e -> okG e v.
Proof.
 intros Cl e Bd. destruct h_big as (_ & _ & H3 & H5).
 set (d:=mkLd cl P h c (lamT (S i)) (kapT ka (S i)) (Z.of_N (RloG cl P)) ((4^Z.of_nat P-(12*Z.of_nat P+16))/4) false h (12*Z.of_nat P+16) kc jc kk).
 assert (HD:LvD d).
 { destruct Cl as [(I2 & ->)|(I3 & ->)].
   - destruct (clsX_D ucf3A (or_intror (or_introl eq_refl))) as [C1 C2].
     exact (lvg_PL ucf3A ka (S (S i)) h c (lamT (S i)) (kapT ka (S i)) false h ltac:(lia) (lamT_ge _) C1 C2 (land_four I2) merge_own).
   - destruct (clsX_D ucb3 (or_introl eq_refl)) as [C1 C2].
     exact (lvg_PL ucb3 ka (S (S i)) h c (lamT (S i)) (kapT ka (S i)) false h ltac:(lia) (lamT_ge _) C1 C2 (land_high I3) merge_own). }
 exact (lin3h41_ok.ok_class d v HD eq_refl eq_refl ltac:(change (4<=P)%nat;(clear - Cl H3 P TK Ti h;lia)) Bd eq_refl).
Qed.
End Own.
Lemma hit_alg p m w rr b c d w1 w2 q1 q2 z g : 4*p=w*m -> b-rr+w1=q1*m -> c-rr+w2=q2*m -> g=w1+4*w2 ->
 p*(32+128*(d-b))-15*z-26-b-4*c=p*(32+128*(d-rr))-15*z-26-rr-4*rr+g+(32*w*(rr-b)-q1-4*q2)*m.
Proof.
 intros H1 H2 H3 ->. transitivity (p*(32+128*(d-rr))-15*z-26-rr-4*rr+(w1+4*w2)+32*(rr-b)*(w*m)-q1*m-4*(q2*m));[|ring].
 rewrite <-H1,<-H2,<-H3. ring.
Qed.
Section Hit.
Variables ka i t r : nat.
Variables B1 B2 : Z.
Local Notation B := (B1+4*B2).
Hypothesis K : (6<=ka)%nat.
Hypothesis I0 : (2<=i)%nat.
Hypothesis TK : (t<=ka)%nat.
Hypothesis F : fits i t r B.
Hypothesis Ti : (2*i+10<=t)%nat.
Let h := (ka+r-1)%nat.
Let P := sizeAt ka i.
Lemma Hbig : (2*S h<=PbK ka)%nat /\ (h<=PL ka 2)%nat /\ (2*h+h+2<=P)%nat /\ (6<=h)%nat. Proof. eapply h_big;eassumption. Qed.
Lemma Hsz : 4*(8*Z.of_nat P+11)<=p4 h. Proof. eapply h_size;eassumption. Qed.
Lemma Ham : 128*(target ka i+wave ka B)+400<=p4 (S h). Proof. eapply amount_size;eassumption. Qed.
Lemma Htp : 24<=target ka i. Proof. eapply target_pos;eassumption. Qed.
Lemma Hwp : 0<wave ka B. Proof. eapply wave_pos;eassumption. Qed.
Lemma bill_own y : Z.of_N y=5*target ka i+19+wave ka B -> allGate (childN ka i) h h 0 y=true.
Proof.
 intro E. destruct Hbig as (_ & _ & H3 & H5).
 pose proof Hsz as S1. pose proof Ham as S2.
 pose proof Htp as T0. pose proof Hwp as W0.
 pose proof (bill_lower ka i ltac:(lia)) as BL. unfold bill in BL.
 assert (Nn:childN ka i=(2*P+4)%nat) by (unfold childN;change (PL ka (S (S i))) with P;unfold P;lia).
 set (M:=(4^N.of_nat (S h))%N). assert (EM:Z.of_N M=p4 (S h)) by apply lin3e481_width.radix_Z.
 assert (U:(8*y<M)%N) by lia.
 set (a:=(M-(2*y+2))%N). assert (Ea:Z.of_N a= -10*target ka i+(-40)+(-2)*wave ka B+1*mZ h) by (rewrite mZ_p4,<-EM;unfold a;lia).
 assert (A4:(4<=a)%N) by lia.
 assert (Wd:forall Y g d q (n:=h),Z.of_N Y=g*target ka i+d+(if g=?5 then 1 else -2)*wave ka B+q*mZ h -> lin3e581_low.companion g d -> okW (lowW Y n)).
 { intros Y g d q n E0 C. destruct (safe_word Y n) as (s & R & _);[|apply okb_ok;eapply okS_okb;rewrite ordinary_tests by apply NF_lowW;exact R].
   intros j J m Hm. rewrite E0 in *. destruct (width_div j h ltac:(unfold n in J;lia)) as [b Eb]. rewrite Eb,Z.mul_assoc in Hm |- *.
   assert (Sg:signs g d (if g=?5 then 1 else -2) /\ ~(3|g)).
   { unfold lin3e581_low.companion in C. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];(split;[unfold signs;cbn;(clear;lia)|intros [q0 Q0];(clear - E H5 I0 M Q0 T0 TK Ti U W0 h;lia)]). }
   destruct Sg as (Sg & N3).
   assert (Cl:clearance (g*target ka i+d+(if g=?5 then 1 else -2)*wave ka B) j).
   { apply (own_clear ka i t r B g d _ j ltac:(lia) TK F Sg N3 ltac:(unfold n,h in J;lia)). intro T.
     exact (lin3e581_wide.companion_clear ka i g d j K I0 C ltac:(lia)). }
   specialize (Cl (m-q*b)). rewrite Z.mul_sub_distr_r in Cl. lia. }
 destruct (wave_div ka i t r B F 3 ltac:(destruct F as (Tr & _);lia)) as [w W]. change (p4 3) with 64 in W.
 pose proof (lin3e580_digit.target_digit ka i) as TD. pose proof (Z.div_mod (5*target ka i+19) 64 ltac:(lia)) as DD. rewrite TD in DD.
 assert (R0:((y+1) mod 64=44 \/ (y+1) mod 64=12)%N).
 { destruct (le_dec 3 i) as [I3|I3].
   - right. assert (Sx:lin3e580_digit.suffixHit i=11) by (destruct i as [|[|[|n]]];[(clear - I0;lia)|(clear - I0;lia)|(clear - I3;lia)|reflexivity]). rewrite Sx in DD.
     symmetry. apply (N.mod_unique _ _ (Z.to_N ((5*target ka i+19)/64+w)));lia.
   - left. assert (Sx:lin3e580_digit.suffixHit i=43) by (replace i with 2%nat by lia;reflexivity). rewrite Sx in DD.
     symmetry. apply (N.mod_unique _ _ (Z.to_N ((5*target ka i+19)/64+w)));lia. }
 assert (Am:(a mod 4=0)%N).
 { pose proof (N.div_mod (y+1) 64 ltac:(lia)) as V. assert (Mq:(M=4*4^N.of_nat h)%N) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   symmetry. destruct R0 as [R0|R0];rewrite R0 in V;[apply (N.mod_unique _ _ (4^N.of_nat h-32*((y+1)/64)-22))|apply (N.mod_unique _ _ (4^N.of_nat h-32*((y+1)/64)-6))];unfold a;(first [clear - A4 BL E H3 H5 I0 M Mq Nn P R0 TK Ti U V W W0 a h; (first [clear - E M Mq V h; lia | clear - E M h; lia | lia]) | clear; lia | lia]). }
 assert (S1':(8*N.of_nat (childN ka i)+7<=4^N.of_nat h)%N) by (apply N2Z.inj_le;rewrite lin3e481_width.radix_Z,Nn;(clear - A4 H3 H5 I0 M P R0 S1 TK Ti a h;lia)).
 apply (lin3e581_prices.both_prices (childN ka i) h h y ltac:((clear - H5 h; lia)) ltac:((clear - H5 h; lia)) ltac:(rewrite Nn;(clear - A4 H3 H5 I0 M P R0 TK Ti a h; lia)) ltac:(rewrite Nn;(clear - A4 H3 H5 I0 M P R0 TK Ti a h; lia)) S1' ltac:((clear - A4 BL E H5 M Nn P R0 W W0 a h; lia)) U R0).
 - exact Am.
 - apply (Wd _ 5 24 0);[rewrite N2Z.inj_add,E;change (Z.of_N 5) with 5;change (5=?5) with true;cbv iota;ring|left;split;reflexivity].
 - apply (Wd _ (-10) (-40) 1);[exact Ea|right;left;split;reflexivity].
 - apply (Wd _ (-10) (-44) 1);[change (-10=?5) with false;cbv iota;rewrite N2Z.inj_sub by exact A4;change (Z.of_N 4) with 4;fold M;fold a;(clear - A4 Ea H5 M R0 a h;lia)|right;right;split;reflexivity].
Qed.
Theorem own_hit Mb Mc b c d : waved ka i h Mb B1 -> waved ka i h Mc B2 ->
 vL (lamT (S i)) (kapT ka (S i)) b=Mb -> vL (lamT (S i)) (kapT ka (S i)) c=Mc ->
 0<=hitY P b c d -> accepts P (hitY P b c d).
Proof.
 intros Wb Wc Eb Ec Y0. destruct Hbig as (H1 & H2 & H3 & H5).
 destruct (class_of ka i h B1 Mb b ltac:(lia) H1 Wb Eb) as [q1 Q1]. destruct (class_of ka i h B2 Mc c ltac:(lia) H1 Wc Ec) as [q2 Q2].
 set (y:=Z.to_N (5*target ka i+19+wave ka B)). pose proof Htp as T0. pose proof Hwp as W0.
 assert (E:Z.of_N y=5*target ka i+19+wave ka B) by (unfold y;rewrite Z2N.id;lia).
 pose proof Ham as S2.
 exists h,h,0%nat.
 assert (R:(Z.to_N (hitY P b c d) mod 4^N.of_nat (S h)=y)%N).
 { apply (lin3e531_accept.mod_price _ y h Y0);[|apply N2Z.inj_lt;rewrite lin3e481_width.radix_Z,E;lia].
   assert (HB:hitY P (residue ka h i) (residue ka h i) d mod mZ h=(5*target ka i+19) mod mZ h).
   { assert (Rr:residue ka h i mod mZ h=residue ka h i) by (unfold residue;apply Z.mod_mod;pose proof (mZ_pos h);lia).
     exact (lin3e272_residue.hit_mod_target P (mZ h) (residue ka h i) (residue ka h i) d (residue ka h i) (target ka i) (regPL ka _ ltac:(lia)) (mZ_pos h)
      (window_multiple ka h i ltac:(lia) H2) (small_residue ka h i ltac:(lia) H1 H2) Rr Rr). }
   destruct (window_multiple ka h i ltac:(lia) H2) as [w Wm]. change (PL ka (S (S i))) with P in Wm.
   assert (P1:4^Z.of_nat (S P)=4*4^Z.of_nat P) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity). rewrite P1 in Wm.
   assert (D:hitY P b c d=hitY P (residue ka h i) (residue ka h i) d+wave ka B+(32*w*(residue ka h i-b)-q1-4*q2)*mZ h).
   { unfold hitY,wave in *. clear - Wm Q1 Q2. revert Wm Q1 Q2. generalize (4^Z.of_nat P). generalize (mZ h),(residue ka h i),(87+30*p4 ka),(Z.of_nat P). intros m rr g z p Wm Q1 Q2.
     apply (hit_alg p m w rr b c d (g*B1) (g*B2) q1 q2 z _ Wm Q1 Q2). ring. }
   rewrite D,Z_mod_plus_full,E. rewrite Z.add_mod,HB,<-Z.add_mod by (pose proof (mZ_pos h);(clear - H P h;lia)). reflexivity. }
 rewrite R. exact (bill_own y E).
Qed.
End Hit.
End lin3ex6_row.

Module lin3h41_four.
Import Znumtheory Zpow_facts lin3e39_inst lin3e9_inv lin3e27_geo lin3h41_class lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma alg6 (c f X:Z) : c*(f*X)=f*(c*X).
Proof. ring. Qed.
Lemma lam_low i : 4<=lamT i.
Proof. destruct (lam_four i) as [q E]. pose proof (lin3e40_w4.lamT_ge i). lia. Qed.
End lin3h41_four.

Module lin3h57_corner.
Import Znumtheory Zpow_facts lin3h30_ladder lin3e39_inst lin3e27_geo lin3h22_values lin3e252_poly lin3h32_line lin3h36_four lin3h41_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Definition P2 (a b:nat) (x:Z) : Prop := 0<=x<=2^Z.of_nat a*lam3^Z.of_nat b.
Lemma lam3_pow2 : 2^147<=lam3.
Proof. rewrite lin3e252_poly.lam3_num. apply Z.leb_le. reflexivity. Qed.
Lemma lam3_one : 1<=lam3.
Proof. pose proof lam3_sixteen. lia. Qed.
Lemma p2_le a b x y : P2 a b y -> 0<=x<=y -> P2 a b x.
Proof. unfold P2. intros [_ H] [A B]. split;[exact A|exact (Z.le_trans _ _ _ B H)]. Qed.
Lemma p2_mul a b a' b' x y : P2 a b x -> P2 a' b' y -> P2 (a+a') (b+b') (x*y).
Proof.
 unfold P2. intros [X0 X1] [Y0 Y1]. rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 split;[apply Z.mul_nonneg_nonneg;assumption|].
 revert X0 X1 Y0 Y1.
 generalize (2^Z.of_nat a),(lam3^Z.of_nat b),(2^Z.of_nat a'),(lam3^Z.of_nat b'). intros p q r s X0 X1 Y0 Y1.
 replace (p*r*(q*s)) with ((p*q)*(r*s)) by ring. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma p2_one : P2 0 0 1.
Proof. unfold P2. change (Z.of_nat 0) with 0. rewrite !Z.pow_0_r. lia. Qed.
Lemma p2_pow n a b x : P2 a b x -> P2 (n*a) (n*b) (x^Z.of_nat n).
Proof.
 intro H. induction n as [|n IH].
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. exact p2_one.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. exact (p2_mul _ _ _ _ _ _ H IH).
Qed.
Lemma p2_const c a : 0<=c<=2^Z.of_nat a -> P2 a 0 c.
Proof. unfold P2. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_r. intro H. exact H. Qed.
Lemma p2_four k : P2 (2*k) 0 (4^Z.of_nat k).
Proof.
 apply p2_const. split;[apply Z.pow_nonneg;lia|].
 rewrite Nat2Z.inj_mul. change (Z.of_nat 2) with 2. rewrite Z.pow_mul_r by lia. change (2^2) with 4. apply Z.le_refl.
Qed.
Lemma p2_lam3 : P2 0 1 lam3.
Proof. unfold P2. change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1. rewrite Z.pow_0_r,Z.pow_1_r. pose proof lam3_one. lia. Qed.
Lemma next_sharp l : 1<=l -> 1<=lamNext l<=16*l^4.
Proof.
 intro L. unfold lamNext,muL.
 assert (A:1<=l*(4*l-3)) by nia.
 assert (B:l*(4*l-3)<=4*l^2) by nia.
 split;[nia|].
 replace (16*l^4) with ((4*l^2)^2) by ring.
 apply Z.pow_le_mono_l. lia.
Qed.
Lemma p2_next a b l : 1<=l -> P2 a b l -> P2 (4+4*a) (0+4*b) (lamNext l).
Proof.
 intros L H. destruct (next_sharp l L) as (N1 & N2).
 apply (p2_le _ _ _ (16*l^Z.of_nat 4));[|change (Z.of_nat 4) with 4;lia].
 apply p2_mul;[apply p2_const;change (Z.of_nat 4) with 4;lia|exact (p2_pow 4 a b l H)].
Qed.
Lemma p2_lam4 : P2 4 4 (lamT 2).
Proof. exact (p2_next 0 1 lam3 lam3_one p2_lam3). Qed.
Lemma p2_lam5 : P2 20 16 (lamT 3).
Proof. pose proof (lam_low 2) as L. exact (p2_next 4 4 (lamT 2) ltac:(lia) p2_lam4). Qed.
Lemma cf_sharp l u k : 1<=l -> (k<=u)%nat -> 0<=cfL l u k<=4^Z.of_nat k*l^Z.of_nat u.
Proof.
 intros L H. unfold cfL,muL.
 assert (P1:0<=(4*l-3)^Z.of_nat k) by (apply Z.pow_nonneg;lia).
 assert (P2':0<=l^Z.of_nat (u-k)) by (apply Z.pow_nonneg;lia).
 split;[apply Z.mul_nonneg_nonneg;assumption|].
 replace (Z.of_nat u) with (Z.of_nat k+Z.of_nat (u-k)) by lia.
 rewrite Z.pow_add_r by lia.
 replace (4^Z.of_nat k*(l^Z.of_nat k*l^Z.of_nat (u-k))) with ((4*l)^Z.of_nat k*l^Z.of_nat (u-k)) by (rewrite Z.pow_mul_l;ring).
 apply Z.mul_le_mono_nonneg_r;[exact P2'|]. apply Z.pow_le_mono_l. lia.
Qed.
Lemma p2_cf a b l u k : 1<=l -> P2 a b l -> (k<=u)%nat -> P2 (2*k+u*a) (0+u*b) (cfL l u k).
Proof.
 intros L H K. apply (p2_le _ _ _ _ (p2_mul _ _ _ _ _ _ (p2_four k) (p2_pow u a b l H))). exact (cf_sharp l u k L K).
Qed.
Lemma coef_sharp u k : (k<=u)%nat -> 0<=coefAt u k<=2^Z.of_nat (2*k)*wt u.
Proof.
 intro H. unfold coefAt. pose proof lam3_one as L. pose proof (wt_pos (u-k)) as W.
 replace (wt u) with (wt ((u-k)+k)) by (f_equal;lia). rewrite wt_add.
 destruct (p2_four k) as (_ & F). change (Z.of_nat 0) with 0 in F. rewrite Z.pow_0_r,Z.mul_1_r in F.
 assert (M:0<=muL lam3^Z.of_nat k<=4^Z.of_nat k*lam3^Z.of_nat k).
 { unfold muL. split;[apply Z.pow_nonneg;lia|]. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. lia. }
 assert (L0:0<=lam3^Z.of_nat k) by (apply Z.pow_nonneg;lia).
 revert M F L0 W. generalize (muL lam3^Z.of_nat k),(4^Z.of_nat k),(lam3^Z.of_nat k),(2^Z.of_nat (2*k)),(wt (u-k)).
 clear. intros mu f l t w M F L0 W. split;[nia|].
 apply (Z.le_trans _ (f*l*w));[apply Z.mul_le_mono_nonneg_r;lia|].
 replace (t*(l*w)) with (t*l*w) by ring. apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Lemma under_wt (a b c m u:nat) X Y : P2 a b X -> 0<=Y<=2^Z.of_nat c*wt u -> (a+c<=147*m)%nat -> X*Y<=wt (u+b+m).
Proof.
 unfold P2. intros [X0 X1] [Y0 Y1] H.
 rewrite (wt_add (u+b) m),(wt_add u b).
 pose proof (wt_pos u) as W. pose proof lam3_one as L. pose proof lam3_pow2 as L2.
 assert (T:2^Z.of_nat a*2^Z.of_nat c<=lam3^Z.of_nat m).
 { rewrite <-Z.pow_add_r by (clear;lia). apply (Z.le_trans _ (2^(147*Z.of_nat m))).
   - apply Z.pow_le_mono_r;(clear - H;lia).
   - rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact L2]. }
 assert (A0:0<=2^Z.of_nat a) by (apply Z.pow_nonneg;lia).
 assert (C0:0<=2^Z.of_nat c) by (apply Z.pow_nonneg;lia).
 assert (B0:0<=lam3^Z.of_nat b) by (apply Z.pow_nonneg;(clear - L;lia)).
 revert X0 X1 Y0 Y1 T A0 C0 B0 W.
 generalize (2^Z.of_nat a),(2^Z.of_nat c),(lam3^Z.of_nat b),(lam3^Z.of_nat m),(wt u). clear.
 intros p r q s w X0 X1 Y0 Y1 T A0 C0 B0 W.
 apply (Z.le_trans _ ((p*q)*(r*w)));[apply Z.mul_le_mono_nonneg;assumption|].
 replace (p*q*(r*w)) with ((p*r)*(q*w)) by ring. apply Z.mul_le_mono_nonneg_r;[nia|exact T].
Qed.
End lin3h57_corner.

Module lin3i31_slack.
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_inst lin3e41_fin lin3h32_line lin3h41_four lin3h57_corner lin3i27_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma p2_weak a a' b b' x : P2 a b x -> (a<=a')%nat -> (b<=b')%nat -> P2 a' b' x.
Proof.
 unfold P2. intros [X0 X1] Ha Hb. split;[exact X0|]. apply (Z.le_trans _ _ _ X1).
 pose proof lam3_one as L.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. lia.
 - apply Z.pow_le_mono_r;lia.
 - apply Z.pow_nonneg. lia.
 - apply Z.pow_le_mono_r;lia.
Qed.
Lemma p2_under a b A B X : P2 a b X -> (a<=A)%nat -> (b<=B)%nat -> X<=2^Z.of_nat A*lam3^Z.of_nat B.
Proof. intros H Ha Hb. exact (proj2 (p2_weak _ _ _ _ _ H Ha Hb)). Qed.
Lemma pow4_one c : (1<=4^c)%nat.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Lemma lam_p2 k : P2 (2*4^k-2) (4^k) (lamT (S k)).
Proof.
 induction k as [|k IH].
 - exact p2_lam3.
 - rewrite lin3e41_fin.lamT_S.
   pose proof (lin3h41_four.lam_low (S k)) as L.
   apply (p2_weak _ _ _ _ _ (p2_next _ _ (lamT (S k)) ltac:(lia) IH)).
   + rewrite (Nat.pow_succ_r' 4 k). pose proof (pow4_one k). lia.
   + rewrite (Nat.pow_succ_r' 4 k). lia.
Qed.
Lemma lam_p2w k : P2 (2*4^k) (4^k) (lamT (S k)).
Proof. apply (p2_weak _ _ _ _ _ (lam_p2 k));lia. Qed.
Definition UfG (J j:nat) : nat := 18*4^(J-j)-6.
Definition KfG (J j:nat) : nat := 9*4^(J-j).
Definition AxG (J j:nat) : nat := 37*4^(S (S J))+15*(J-j)+13-16*4^(S (S j)).
Definition BxG (J j:nat) : nat := 18*4^(S (S J))-8*4^(S (S j)).
Definition BfG (J j:nat) : Z := 2^Z.of_nat (AxG J j)*lam3^Z.of_nat (BxG J j).
Lemma bf_p2 J j : P2 (AxG J j) (BxG J j) (BfG J j).
Proof.
 unfold P2,BfG. pose proof lam3_one. split;[|apply Z.le_refl].
 apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
Lemma bf_one J j : 1<=BfG J j.
Proof.
 unfold BfG. pose proof lam3_one as L.
 assert (A:1<=2^Z.of_nat (AxG J j)) by (apply (Z.pow_le_mono_r 2 0);lia).
 assert (B:1<=lam3^Z.of_nat (BxG J j)).
 { apply (Z.le_trans _ (1^Z.of_nat (BxG J j)));[rewrite Z.pow_1_l;lia|apply Z.pow_le_mono_l;lia]. }
 nia.
Qed.
Local Open Scope nat_scope.
Lemma ar1 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(0+(2*(9*p)+(18*p-6)*(2*(4*q)))) <= 37*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (18*S p-6) with (18*p+12) by lia.
 replace ((18*p+12)*(2*(4*q))) with (144*(p*q)+96*q) by ring.
 replace (S p*q) with (p*q+q) by ring. assert (Z:16*p<=p*q) by nia. revert Z. generalize (p*q). intros z Z. lia.
Qed.
Lemma ar2 p q : 1<=p -> 16<=q -> 0+8*q+(0+(0+(18*p-6)*(4*q))) <= 18*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (18*S p-6) with (18*p+12) by lia.
 replace ((18*p+12)*(4*q)) with (72*(p*q)+48*q) by ring.
 replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma ar3 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(37*(4*(p*q))+15*c+13-16*(4*q)+(2*1+4*(2*(4*q)))) <= 37*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma ar4 p q : 1<=p -> 16<=q -> 0+8*q+(18*(4*(p*q))-8*(4*q)+(0+4*(4*q))) <= 18*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Local Close Scope nat_scope.
Lemma slack_one J j : (j<J)%nat ->
 let l:=lamT (S (S (S j))) in let l1:=lamT (S (S (S (S j)))) in
 8192*l^8*(1*cfL l1 (UfG J (S j)) (KfG J (S j)))<=BfG J j /\
 8192*l^8*(BfG J (S j)*cfL l1 4 1)<=BfG J j.
Proof.
 intros Hj l l1.
 pose proof (lin3h41_four.lam_low (S (S (S j)))) as L. pose proof (lin3h41_four.lam_low (S (S (S (S j))))) as L1.
 fold l in L. fold l1 in L1.
 assert (C13:P2 13 0 8192) by (apply p2_const;change (Z.of_nat 13) with 13;lia).
 pose proof (p2_pow 8 _ _ _ (lam_p2w (S (S j)))) as E8. change (Z.of_nat 8) with 8 in E8. fold l in E8.
 pose proof (lam_p2w (S (S (S j)))) as P1. fold l1 in P1.
 set (c:=(J-S j)%nat). assert (EJ:J=(S j+c)%nat) by (unfold c;lia).
 assert (E1:(4^(S (S J))=4*(4^c*4^(S (S j))))%nat).
 { rewrite EJ. replace (S (S (S j+c))) with (S (c+S (S j))) by lia. rewrite Nat.pow_succ_r',Nat.pow_add_r. reflexivity. }
 assert (E2:(4^(J-j)=4*4^c)%nat) by (replace (J-j)%nat with (S c) by lia;apply Nat.pow_succ_r').
 assert (E3:(4^(S (S (S j)))=4*4^(S (S j)))%nat) by apply Nat.pow_succ_r'.
 assert (E4:(4^(J-S j)=4^c)%nat) by reflexivity.
 assert (Q16:(16<=4^(S (S j)))%nat).
 { rewrite !Nat.pow_succ_r'. pose proof (pow4_one j). lia. }
 pose proof (pow4_one c) as P1c.
 split.
 - assert (HK:(KfG J (S j)<=UfG J (S j))%nat) by (unfold KfG,UfG;rewrite E4;lia).
   pose proof (p2_cf _ _ l1 (UfG J (S j)) (KfG J (S j)) ltac:(lia) P1 HK) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ p2_one F)) as X.
   unfold BfG. apply (p2_under _ _ (AxG J j) (BxG J j) _ X).
   + unfold AxG,UfG,KfG. rewrite E1,E3,E4. replace (J-j)%nat with (S c) by lia. exact (ar1 _ _ c P1c Q16).
   + unfold BxG,UfG. rewrite E1,E3,E4. exact (ar2 _ _ P1c Q16).
 - pose proof (p2_cf _ _ l1 4 1 ltac:(lia) P1 ltac:(lia)) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ (bf_p2 J (S j)) F)) as X.
   unfold BfG at 2. apply (p2_under _ _ (AxG J j) (BxG J j) _ X).
   + unfold AxG. rewrite E1,E3. replace (J-j)%nat with (S c) by lia. replace (J-S j)%nat with c by reflexivity.
     exact (ar3 _ _ c P1c Q16).
   + unfold BxG. rewrite E1,E3. exact (ar4 _ _ P1c Q16).
Qed.
Lemma row_lam ka cl h0 kc0 jc0 kk0 fa fb fw j :
 dlam (rowT ka 2 cl h0 kc0 jc0 kk0 fa fb fw j)=lamT (S (S (S j))).
Proof. destruct j;reflexivity. Qed.
Theorem step_ok ka cl h0 kc0 jc0 kk0 fa fb fw J j : (j<J)%nat ->
 stepOK ka 2 cl h0 kc0 jc0 kk0 fa fb fw (UfG J) (KfG J) (BfG J) j.
Proof.
 intro Hj. unfold stepOK. rewrite !row_lam.
 destruct (slack_one J j Hj) as (S1 & S2).
 pose proof (pow4_one (J-S j)) as P1c.
 assert (E2:(4^(J-j)=4*4^(J-S j))%nat) by (replace (J-j)%nat with (S (J-S j)) by lia;apply Nat.pow_succ_r').
 split;[unfold KfG,UfG;lia|]. split;[unfold UfG;lia|]. split;[unfold KfG;lia|].
 split;[unfold UfG;rewrite E2;lia|]. split;[unfold UfG,KfG;rewrite E2;lia|].
 split;[exact (bf_one J (S j))|]. exact (conj S1 S2).
Qed.
End lin3i31_slack.

Module lin3i31_base.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e9_inv lin3e34_tr lin3e27_geo
 lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e302_pure lin3e38_lvl lin3h32_band lin3h32_line lin3e581_range lin3e267_class lin3e270_range
 lin3h36_four lin3h41_four lin3h57_corner lin3i27_rect lin3i31_slack.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma lin_pow J : (J<=4^J)%nat.
Proof. pose proof (Nat.pow_gt_lin_r 4 J ltac:(lia)). lia. Qed.
Lemma root_corner J U' : (19*4^(S (S J))<=U')%nat ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) (UfG J 0) (KfG J 0)*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intro HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1.
 assert (HK:(KfG J 0<=UfG J 0)%nat) by (unfold KfG,UfG;rewrite Nat.sub_0_r;lia).
 pose proof (p2_cf _ _ (lamT 3) (UfG J 0) (KfG J 0) ltac:(lia) p2_lam5 HK) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ p2_one (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) (4^(S (S J))) 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*4^(S (S J)))%nat);
   [unfold UfG,KfG;rewrite Nat.sub_0_r,!Nat.pow_succ_r';(clear - L4 P1;lia)|];
   assert (HB:(4+B+4^(S (S J))<=U')%nat);
   [revert HU;unfold UfG;rewrite Nat.sub_0_r,!Nat.pow_succ_r';(clear - L4 P1;lia)|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
Lemma root_slack J U' : (19*4^(S (S J))<=U')%nat ->
 2^40*lamT 2^8*(BfG J 0*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intro HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1. pose proof (lin_pow J) as PJ.
 pose proof (p2_cf _ _ (lamT 3) 4 1 ltac:(clear - L5;lia) p2_lam5 ltac:(clear;lia)) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ (bf_p2 J 0) (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) (4^(S (S J))) 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*4^(S (S J)))%nat);
   [unfold AxG;rewrite Nat.sub_0_r;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';lia|];
   assert (HB:(4+B+4^(S (S J))<=U')%nat);
   [revert HU;unfold BxG;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';lia|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
End lin3i31_base.

Module lin3x17_dig.
Import Znumtheory Zpow_facts lin3e514_deficit lin3e223_place lin3e302_pure lin3h41_class lin3h32_rows lin3e9_inv lin3e27_geo lin3e39_inst
 lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h41_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma occurs_form u k : (3*k<=2*u+2)%nat -> lin3x17_row.occurs (cfL lam3 u k*(muL lam2*lam2^2)).
Proof.
 intro H. exists u,k. split;[exact H|]. rewrite (lin3h32_rows.cf_coef u k ltac:(lia)). unfold wt.
 change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite Z.pow_1_r. reflexivity.
Qed.
End lin3x17_dig.
