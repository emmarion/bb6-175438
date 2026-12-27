(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e208_to_e371_end e213_to_e221_partial e221_to_e613_wide
 e224_to_e483_uniform e229_to_e302_slope e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e267_to_e581_range e272_to_e317_one e272_to_h69_last
 e27_to_e38_up e290_to_e549_weight e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge
 e415_to_h63_point e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e536_to_e564_small e558_to_h89_step e570_to_e617_path e645_to_x17_dig
 e697_to_h22_four e83_to_e89_tokj e84_to_zq_form e92_to_e509_factor ex6_to_h24_blank h09_to_h50_depth h20_to_h30_restart h32_to_x21_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3i25_band.
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3i25_sizes.
Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Definition irrBand (n res:nat) : Prop :=
 farE (exitSize n) (Pnx (upperP (level n))) (level n-4)+3<=res.
End lin3i25_band.

Module lin3h12_join.
Import Znumtheory Zpow_facts lin3e201_law lin3e203_ret lin3e203_parent lin3e213_train lin3e216_room lin3e218_space lin3e532_budget lin3e93_sweep.
Local Open Scope nat_scope.
Lemma ample_room t z g : 20<=t -> sizeV t<=z -> lin3e218_space.ample z g ->
 needed t<=g /\ roomV t g.
Proof.
 intros P Z0 G.
 pose proof (frozen_bound _ P) as F.
 pose proof (compare_p4 (front t) z ltac:(unfold front,sizeV in *;lia)).
 pose proof (compare_p4 (sizeV t) z Z0).
 pose proof (four_pos z). pose proof (four_pos (sizeV t)).
 unfold lin3e218_space.ample in G. unfold frozenLen in F.
 assert (E:power (sizeV t)=(64*p4 (sizeV t))%Z).
 { unfold power. rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 3)%Z with 64%Z. lia. }
 unfold roomV. rewrite E. lia.
Qed.
Lemma credit_reserve res e E f : e+2<=E -> E+2<=res -> creditAt res e f -> (38*p4 E<=Z.of_nat f)%Z.
Proof.
 intros A B C. unfold creditAt,power in C.
 replace (4^Z.of_nat (e+3))%Z with (64*p4 e)%Z in C
   by (rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia;change (4^Z.of_nat 3)%Z with 64%Z;lia).
 pose proof (compare_p4 (S (S e)) E ltac:(lia)) as H1. pose proof (compare_p4 (S (S E)) res ltac:(lia)) as H2.
 rewrite !fourS in H1,H2. pose proof (four_pos e). lia.
Qed.
End lin3h12_join.

Module lin3i27_grow.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e221_loop lin3e532_budget lin3e93_sweep lin3h09_side lin3e560_gap lin3e233_train lin3e41_tow
 lin3e536_flow lin3e521_scale lin3e242_limit lin3e520_gaps lin3e226_space lin3h12_join lin3e537_cross lin3e508_dist lin3e20_zone lin3e223_place
 lin3h17_e512_turn lin3h22_values lin3e213_train lin3e42_fast lin3e583_four lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed
 lin3h50_bridge lin3h53_stack lin3h56_stack lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Lemma farX_pos e C J : 1<=farX e C J.
Proof. unfold farX,exitOf. lia. Qed.
Lemma far_touch e C J p : S p=farX e C J -> lin3e242_limit.finalSize (PEof (rowP C J)) p=farE e C (S J).
Proof.
 intro H. change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 change (exitOf C J (farE e C J)) with (farX e C J). unfold touchOf. rewrite <-H. f_equal. lia.
Qed.
Lemma far_life e C J p : S p=farX e C J ->
 3+z3 (S (Pnx (rowP C J))) (p+PEof (rowP C J))=farX e C (S J).
Proof.
 intro H. unfold farX at 1. unfold exitOf. rewrite <-(far_touch e C J p H).
 change (rowP C (S J)) with (Pnx (rowP C J)). unfold lin3e242_limit.finalSize. f_equal. f_equal. lia.
Qed.
Lemma farX_up e C J : 2<=e -> S (farX e C J)<=farX e C (S J).
Proof.
 intro H. rewrite (farX_step e C (S J) H). pose proof (proj2 (farE_mono e C J H)). lia.
Qed.
Lemma farX_le e C J k : 2<=e -> farX e C J<=farX e C (J+k).
Proof.
 intro H. induction k as [|k IH];[rewrite Nat.add_0_r;apply le_n|].
 replace (J+S k) with (S (J+k)) by lia. pose proof (farX_up e C (J+k) H). lia.
Qed.
Lemma pow4_pos c : 1<=4^c.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Local Opaque lin3h22_values.amountAt.
Section Tower.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Fixpoint baseT (i:nat) : Z :=
 match i with 0 => childClock d2 (amK ka) 0 | S j => childClock (dsc j) (baseT j) 0 end.
Definition lowD (i:nat) : ldat := match i with 0 => d2 | S j => dsc j end.
Definition lowR (i:nat) : Z := match i with 0 => amK ka | S j => baseT j end.
Lemma baseT_low i : baseT i=childClock (lowD i) (lowR i) 0.
Proof. destruct i;cbn [baseT lowD lowR];reflexivity. Qed.
Fixpoint rowsUp (i c:nat) : rowsT :=
 match c with 0 => [] | S c' => (dsc i,baseT i,3*4^c'-3)::rowsUp (S i) c' end.
Lemma rows_length c : forall i, length (rowsUp i c)=c.
Proof. induction c as [|c IH];intro i;[reflexivity|]. cbn [rowsUp length]. rewrite IH. reflexivity. Qed.
Lemma rows_cnt i c q : cnt (rowsUp i c) q=4^c*q.
Proof. rewrite cnt_len,rows_length. reflexivity. Qed.
Lemma rows_moved c : forall i, moved (rowsUp i c) 9++[(dsc (i+c),baseT (i+c),0)]=rowsUp i (S c).
Proof.
 induction c as [|c IH];intro i.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [rowsUp moved app]. replace (i+S c) with (S i+c) by lia. rewrite (IH (S i)). rewrite rows_cnt.
   cbn [rowsUp]. f_equal. f_equal. rewrite (Nat.pow_succ_r' 4 c). pose proof (pow4_pos c). lia.
Qed.
Definition irrGrown (FbN:N) (tail:side) (m y:nat) (c:Q*tape) : Prop :=
 let h:=3*4^m-3 in let D:=2*S (thirdDate h)+2 in
 exists z y0 v,
  lin3h09_side.irrFar n FbN false (farX e C (S m)) y tail (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (rowsUp 0 m) y0 (singleton (rowP C (S m)) v) /\
  narrowSeed (rowP C (S m)) v /\ readyK ka D.
Definition irrTouched (FbN:N) (tail:side) (m g:nat) (c:Q*tape) : Prop :=
 let h:=3*4^m-3+4^m in let D:=2*S (thirdDate h)+2 in
 exists z y1 tok,
  lin3h09_side.irrFar n FbN true (farE e C (S (S m))) g tail (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y1 /\ stackOver (moved (rowsUp 0 m) 1) y1 (fresh tok) /\
  strongPrice (farE e C (S (S m))-1) tok /\ present (dsc m) (baseT m) 1 (fresh tok) /\ readyK ka D.
Definition towerOK (m:nat) : Prop :=
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\ RegA (dP (dsc i)) /\
    (forall j, j<=3*4^c-3 -> routePaid (dsc i) (baseT i) j) /\
    (forall u, u<=3*4^(S c)-3 -> rowIn (dsc i) (baseT i) u=childClock (lowD i) (lowR i) u)) /\
 loneAdmission (dsc m) (baseT m) /\ initialBill (dsc m) (baseT m).
Lemma tower_linked m : towerOK m -> forall c i, i+c=m ->
 linkedC (rowsUp i c) (dP (dsc m)) (rowIn (dsc m) (baseT m)) 0 9.
Proof.
 intros (T & _). induction c as [|c IH];intros i E;[exact I|].
 cbn [rowsUp linkedC]. destruct (T i (S c) E) as (EP & RA & Pay & _).
 destruct (T (S i) c ltac:(lia)) as (EP1 & _ & _ & In1). pose proof (pow4_pos c) as Pc.
 split;[exact RA|]. split.
 { intros j Hj. apply Pay. rewrite rows_cnt in Hj. rewrite (Nat.pow_succ_r' 4 c). lia. }
 split.
 { destruct c as [|c'].
   - cbn [rowsUp botP]. replace m with (S i) by lia. rewrite EP1,EP. reflexivity.
   - cbn [rowsUp botP]. rewrite EP1,EP. reflexivity. }
 split;[|exact (IH (S i) ltac:(lia))].
 intros j Hj. rewrite rows_cnt in Hj. cbn [lowD lowR] in In1.
 destruct c as [|c'].
 - cbn [rowsUp botF botU]. replace m with (S i) by lia. change (3*4^0-3+j) with j. change (0+j) with j.
   apply In1. change (4^0) with 1 in Hj. change (4^1) with 4. lia.
 - cbn [rowsUp botF botU]. pose proof (pow4_pos c') as Pc'. rewrite (Nat.pow_succ_r' 4 c') in *.
   replace (thirdDate (3*4^c'-3)+j) with (3*(4*4^c')-3+j) by (unfold thirdDate;lia).
   apply In1. rewrite (Nat.pow_succ_r' 4 (S c')),(Nat.pow_succ_r' 4 c'). lia.
Qed.
Lemma linkedC_less (l:rowsT) P0 f0 u0 q q' : q'<=q -> linkedC l P0 f0 u0 q -> linkedC l P0 f0 u0 q'.
Proof.
 intro H. induction l as [|[[d r] h] l IH];[exact (fun x=>x)|].
 intros (RA & Pay & EP & Ein & Lk). pose proof (Nat.pow_nonzero 4 (length l) ltac:(lia)) as Pl.
 assert (Hc:cnt l q'<=cnt l q) by (rewrite !cnt_len;nia).
 split;[exact RA|]. split;[intros i Hi;apply Pay;lia|]. split;[exact EP|].
 split;[intros i Hi;apply Ein;lia|exact (IH Lk)].
Qed.
Lemma tower_bottom m : towerOK m -> dP d2=C -> botP (rowsUp 0 m) (dP (dsc m))=Pnx (dP d2).
Proof.
 intros (T & _) E2. rewrite E2. destruct m as [|m'].
 - cbn [rowsUp botP]. rewrite (proj1 (T 0 0 eq_refl)). reflexivity.
 - cbn [rowsUp botP]. rewrite (proj1 (T 0 (S m') eq_refl)). reflexivity.
Qed.
Lemma tower_clock m : towerOK m -> forall i, i<=9*4^m ->
 botF (rowsUp 0 m) (rowIn (dsc m) (baseT m)) (botU (rowsUp 0 m) 0+i)=childClock d2 (amK ka) (3*4^m-3+i).
Proof.
 intros (T & _) i Hi. destruct (T 0 m eq_refl) as (_ & _ & _ & In0). cbn [lowD lowR] in In0. pose proof (pow4_pos m) as Pm. destruct m as [|m'].
 - cbn [rowsUp botF botU]. change (3*4^0-3+i) with i. change (0+i) with i. apply In0.
   change (4^0) with 1 in Hi. change (4^1) with 4. lia.
 - cbn [rowsUp botF botU]. pose proof (pow4_pos m') as Pm'. rewrite (Nat.pow_succ_r' 4 m') in *.
   replace (thirdDate (3*4^m'-3)+i) with (3*(4*4^m')-3+i) by (unfold thirdDate;lia).
   apply In0. rewrite (Nat.pow_succ_r' 4 (S m')),(Nat.pow_succ_r' 4 m'). lia.
Qed.
Definition gapOK (f m y:nat) : Prop :=
 (Z.of_nat f-32*p4 (farX e C (S m))<=Z.of_nat y)%Z /\ y<=f.
Lemma pay_step res f E E' y : exitSize n<=E -> S E<=E' -> E'+3<=res -> creditAt res e f ->
 (Z.of_nat f-32*p4 E<=Z.of_nat y)%Z ->
 (38*p4 E'<=Z.of_nat y /\ Z.of_nat f-32*p4 E'<=Z.of_nat y-24*p4 E')%Z.
Proof.
 intros H0 H1 H2 Cr Lo.
 pose proof (lin3h12_join.credit_reserve res e (S E') f ltac:(lia) ltac:(lia) Cr) as R.
 rewrite fourS in R. pose proof (lin3e508_dist.quad_le (S E) E' H1) as Q. rewrite fourS in Q.
 pose proof (lin3e508_dist.quad_pos E). lia.
Qed.
End Tower.
End lin3i27_grow.

Module lin3ex6u_c_i27_grow.
Import Znumtheory Zpow_facts lin3e221_loop lin3e532_budget lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow lin3e536_flow lin3e521_scale
 lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3h17_e512_turn
 lin3h22_values lin3e42_fast lin3e583_four lin3e583_block lin3e570_row lin3e570_ready lin3i25_sizes lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT lin3h22_values.amountAt.
Section Tower.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation C := (Pnx (upperP (level n))).
Local Notation baseT := (lin3i27_grow.baseT n d2 dsc).
Local Notation baseT_low := (lin3i27_grow.baseT_low n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Definition towerOK (m:nat) : Prop :=
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\ RegA (dP (dsc i)) /\
    (forall j, j<=3*4^c-3 -> routePaid (dsc i) (baseT i) j) /\
    (forall u, u<=3*4^(S c)-3 -> rowIn (dsc i) (baseT i) u=childClock (lowD i) (lowR i) u)) /\
 loneAdmission (dsc m) (baseT m) /\ initialBill (dsc m) (baseT m).
Theorem tower_rects (m:nat) (Wt:nat->Z) (Ut Kt:nat->nat) :
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\
    rowRect (dsc i) (Wt i) (childClock (lowD i) (lowR i)) (Ut i) (Kt i) /\
    12*4^c<=Ut i /\ 6*4^c<=Kt i) ->
 towerOK m.
Proof.
 intro H. split.
 - intros i c E. destruct (H i c E) as (EP & R & HU & HK). pose proof (pow4_pos c) as Pc.
   rewrite (baseT_low i). split;[exact EP|]. split;[exact (proj1 (proj2 R))|]. split.
   + intros j Hj. exact (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ _ R j ltac:(lia) ltac:(lia)).
   + intros u Hu. symmetry. apply (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R u).
     rewrite (Nat.pow_succ_r' 4 c) in Hu. lia.
 - destruct (H m 0 ltac:(lia)) as (_ & R & HU & HK). change (4^0) with 1 in HU,HK. rewrite (baseT_low m). split.
   + exact (lin3ex6u_c_h50_bridge.rect_lone _ _ _ _ _ R).
   + exact (lin3ex6u_c_h50_bridge.rect_bill _ _ _ _ _ R ltac:(lia) ltac:(lia)).
Qed.
End Tower.
End lin3ex6u_c_i27_grow.

Module lin3h53_three.
Import Znumtheory Zpow_facts lin3e221_loop lin3h12_route lin3e41_tow lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma rect_ext e W x x' U K : rowRect e W x U K -> (forall u, u<=U -> x u=x' u) -> rowRect e W x' U K.
Proof.
 intros (A & B & C & D & E & F & G) H. refine (conj A (conj B (conj C (conj D (conj E (conj _ G)))))).
 intros u Hu. rewrite <-(H u Hu). exact (F u Hu).
Qed.
Import lin3e93_sweep lin3e288_reserve lin3e39_inst lin3e514_deficit lin3e34_tr lin3e525_tick lin3h32_line lin3h32_rows lin3h36_four lin3e570_row
 lin3e570_ready.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lam3 kap3K kapT lamT.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Theorem three_clock ka w U2 K2 U3 K3 U' :
 9<=ka -> RL ka (4*U'+24) -> RL ka (4*(U'+9)+24) ->
 lin3ex6_open.openReady ka ->
 rowRect (e2 ka) (W2 ka) (amF ka) U2 K2 -> 16+4*U3<=U2 -> 6+2*U3<=K2 ->
 K3<=U3 -> (cfL (lamT 2) U3 K3*coefAt 4 1<=wt U')%Z ->
 rowRect (e4 ka w) (W4 ka (coefAt 4 1)) (childClock (e2 ka) (@lin3h22_values.amountAt true ka 0)) U3 K3.
Proof.
 intros K HU HU9 Lf R2 H2 HK2 HK Top.
 set (G:=Z.to_N (Z.max (4096*(p4 (upstairs ka)*p4 (upstairs ka))) (B0of (upstairs ka) (dM (e2 ka))))).
 pose proof (lin3ex6u_c_h50_bridge.list_length (e2 ka) (amF ka) 5) as Len. change (5/2) with 2 in Len.
 pose proof (lin3h42_four.three_from_two ka w U2 K2 4 (rowList (e2 ka) (@lin3h22_values.amountAt true ka 0) 5) G U3 K3 U' K HU HU9 Lf R2
   (lin3ex6u_c_h50_bridge.ladder_list (e2 ka) (W2 ka) (amF ka) U2 K2 R2 4)) as T.
 rewrite Len in T. specialize (T ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (Ri:rich (upstairs ka) G) by (unfold rich,G;lia).
 assert (G0:readyGap (e2 ka) (rowList (e2 ka) (@lin3h22_values.amountAt true ka 0) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. change (dP (e2 ka)) with (upstairs ka). unfold G. lia. }
 apply (lin3h53_three.rect_ext _ _ _ _ _ _ (T Ri G0 HK ltac:(lia) Top)).
 intros n Hn.
 exact (lin3h52_entry.xin_clock (e2 ka) (W2 ka) (amF ka) U2 K2 R2 0 n G ltac:(clear - H2 Hn;lia) ltac:(clear - HK2 Hn;lia)).
Qed.
End lin3h53_three.

Module lin3i35_chain.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e9_inv lin3e34_tr lin3e27_geo
 lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e302_pure lin3e38_lvl lin3e15_ucls lin3e39_ncfz lin3h32_band lin3h32_line lin3e581_range
 lin3e267_class lin3e270_range lin3h41_class lin3h36_four lin3h41_four lin3h51_adm lin3h57_corner lin3i27_rect lin3i31_slack lin3i31_base.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma clock_link d f r u : lin3e41_tow.ChD d f ->
 lin3e570_row.rowIn f (childClock d r 0%nat) u=childClock d r u.
Proof.
 intros (_ & L & K & _). unfold lin3e570_row.rowIn,childClock,lin3e566_weight.childTerm. rewrite L,K. reflexivity.
Qed.
Section ChainX.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (Uf Kf:nat->nat) (Bf:nat->Z).
Local Notation rowX := (rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Definition stepX (j:nat) : Prop :=
 (Kf (S j)<=Uf (S j))%nat /\ (4<=Uf (S j))%nat /\ (1<=Kf (S j))%nat /\
 (12+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat /\ 1<=Bf (S j) /\
 8192*dlam (rowX j)^8*(1*cfL (dlam (rowX (S j))) (Uf (S j)) (Kf (S j)))<=Bf j /\
 8192*dlam (rowX j)^8*(Bf (S j)*cfL (dlam (rowX (S j))) 4 1)<=Bf j.
End ChainX.
Definition UfN (J j:nat) : nat := 13*4^(J-j)-4.
Definition KfN (J j:nat) : nat := 7*4^(J-j)-3.
Definition AxN (J j:nat) : nat := 27*4^(S (S J))+15*(J-j)+13-16*4^(S (S j)).
Definition BxN (J j:nat) : nat := 13*4^(S (S J))-8*4^(S (S j)).
Definition BfN (J j:nat) : Z := 2^Z.of_nat (AxN J j)*lam3^Z.of_nat (BxN J j).
Lemma bn_p2 J j : P2 (AxN J j) (BxN J j) (BfN J j).
Proof.
 unfold P2,BfN. pose proof lam3_one. split;[|apply Z.le_refl].
 apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
Lemma bn_one J j : 1<=BfN J j.
Proof.
 unfold BfN. pose proof lam3_one as L.
 assert (A:1<=2^Z.of_nat (AxN J j)) by (apply (Z.pow_le_mono_r 2 0);lia).
 assert (B:1<=lam3^Z.of_nat (BxN J j)).
 { apply (Z.le_trans _ (1^Z.of_nat (BxN J j)));[rewrite Z.pow_1_l;lia|apply Z.pow_le_mono_l;lia]. }
 nia.
Qed.
Local Open Scope nat_scope.
Lemma an1 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(0+(2*(7*p-3)+(13*p-4)*(2*(4*q)))) <= 27*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (13*S p-4) with (13*p+9) by lia.
 replace (7*S p-3) with (7*p+4) by lia.
 replace ((13*p+9)*(2*(4*q))) with (104*(p*q)+72*q) by ring.
 replace (S p*q) with (p*q+q) by ring. assert (Z:16*p<=p*q) by nia. revert Z. generalize (p*q). intros z Z. lia.
Qed.
Lemma an2 p q : 1<=p -> 16<=q -> 0+8*q+(0+(0+(13*p-4)*(4*q))) <= 13*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (13*S p-4) with (13*p+9) by lia.
 replace ((13*p+9)*(4*q)) with (52*(p*q)+36*q) by ring.
 replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma an3 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(27*(4*(p*q))+15*c+13-16*(4*q)+(2*1+4*(2*(4*q)))) <= 27*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma an4 p q : 1<=p -> 16<=q -> 0+8*q+(13*(4*(p*q))-8*(4*q)+(0+4*(4*q))) <= 13*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Local Close Scope nat_scope.
Lemma slack_exact J j : (j<J)%nat ->
 let l:=lamT (S (S (S j))) in let l1:=lamT (S (S (S (S j)))) in
 8192*l^8*(1*cfL l1 (UfN J (S j)) (KfN J (S j)))<=BfN J j /\
 8192*l^8*(BfN J (S j)*cfL l1 4 1)<=BfN J j.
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
 assert (E3:(4^(S (S (S j)))=4*4^(S (S j)))%nat) by apply Nat.pow_succ_r'.
 assert (E4:(4^(J-S j)=4^c)%nat) by reflexivity.
 assert (Q16:(16<=4^(S (S j)))%nat).
 { rewrite !Nat.pow_succ_r'. pose proof (pow4_one j). lia. }
 pose proof (pow4_one c) as P1c.
 split.
 - assert (HK:(KfN J (S j)<=UfN J (S j))%nat) by (unfold KfN,UfN;rewrite E4;lia).
   pose proof (p2_cf _ _ l1 (UfN J (S j)) (KfN J (S j)) ltac:(lia) P1 HK) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ p2_one F)) as X.
   unfold BfN. apply (p2_under _ _ (AxN J j) (BxN J j) _ X).
   + unfold AxN,UfN,KfN. rewrite E1,E3,E4. replace (J-j)%nat with (S c) by lia. exact (an1 _ _ c P1c Q16).
   + unfold BxN,UfN. rewrite E1,E3,E4. exact (an2 _ _ P1c Q16).
 - pose proof (p2_cf _ _ l1 4 1 ltac:(lia) P1 ltac:(lia)) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ (bn_p2 J (S j)) F)) as X.
   unfold BfN at 2. apply (p2_under _ _ (AxN J j) (BxN J j) _ X).
   + unfold AxN. rewrite E1,E3. replace (J-j)%nat with (S c) by lia. replace (J-S j)%nat with c by reflexivity.
     exact (an3 _ _ c P1c Q16).
   + unfold BxN. rewrite E1,E3. exact (an4 _ _ P1c Q16).
Qed.
Theorem step_exact ka cl h0 kc0 jc0 kk0 fa fb fw J j : (j<J)%nat ->
 stepX ka 2 cl h0 kc0 jc0 kk0 fa fb fw (UfN J) (KfN J) (BfN J) j.
Proof.
 intro Hj. unfold stepX. rewrite !row_lam.
 destruct (slack_exact J j Hj) as (S1 & S2).
 pose proof (pow4_one (J-S j)) as P1c.
 assert (E2:(4^(J-j)=4*4^(J-S j))%nat) by (replace (J-j)%nat with (S (J-S j)) by lia;apply Nat.pow_succ_r').
 split;[unfold KfN,UfN;lia|]. split;[unfold UfN;lia|]. split;[unfold KfN;lia|].
 split;[unfold UfN;rewrite E2;lia|]. split;[unfold UfN,KfN;rewrite E2;lia|].
 split;[exact (bn_one J (S j))|]. exact (conj S1 S2).
Qed.
Lemma root_cornerN J mm U' : (27*4^(S (S J))+15*J<=147*mm)%nat -> (13*4^(S (S J))+mm<=U')%nat ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) (UfN J 0) (KfN J 0)*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intros Hm HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1.
 assert (HK:(KfN J 0<=UfN J 0)%nat) by (unfold KfN,UfN;rewrite Nat.sub_0_r;lia).
 pose proof (p2_cf _ _ (lamT 3) (UfN J 0) (KfN J 0) ltac:(lia) p2_lam5 HK) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(clear;lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ p2_one (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) mm 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*mm)%nat);
   [revert Hm;unfold UfN,KfN;rewrite Nat.sub_0_r,!Nat.pow_succ_r';lia|];
   assert (HB:(4+B+mm<=U')%nat);
   [revert HU;unfold UfN;rewrite Nat.sub_0_r,!Nat.pow_succ_r';lia|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
Lemma root_slackN J mm U' : (27*4^(S (S J))+15*J<=147*mm)%nat -> (13*4^(S (S J))+mm<=U')%nat ->
 2^40*lamT 2^8*(BfN J 0*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intros Hm HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1.
 pose proof (p2_cf _ _ (lamT 3) 4 1 ltac:(lia) p2_lam5 ltac:(lia)) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ (bn_p2 J 0) (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) mm 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*mm)%nat);
   [revert Hm;unfold AxN;rewrite Nat.sub_0_r;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';(clear - L4 P1;lia)|];
   assert (HB:(4+B+mm<=U')%nat);
   [revert HU;unfold BxN;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';(clear - L4 P1;lia)|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
End lin3i35_chain.

Module lin3ex6u_c_i27_rect.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e34_tr lin3h17_e546_gate lin3e525_tick lin3h22_values
 lin3e302_pure lin3e38_lvl lin3e15_ucls lin3h32_line lin3e581_range lin3e267_class lin3e270_range lin3e39_ncfz lin3h51_adm lin3i27_rect lin3i35_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma rect_clock e e1 W1 x1 r U1 K1 : lin3e41_tow.ChD e e1 -> rowRect e1 W1 x1 U1 K1 ->
 x1 0%nat=childClock e r 0%nat -> rowRect e1 W1 (childClock e r) U1 K1.
Proof.
 intros C R E. apply (lin3h53_three.rect_ext _ _ _ _ _ _ R). intros m Hm.
 rewrite (lin3ex6u_c_h50_bridge.rect_input e1 W1 x1 U1 K1 R m Hm),E. exact (clock_link e e1 r m C).
Qed.
Theorem next_clock ka i cl h kc jc kk a b w W x U K U1 K1 B :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> rowRect e W x U K ->
 1024*B*(cfL l 4 1*W)<=(l-1)*(4^Z.of_nat (PL ka (S i)))^4 ->
 (K1<=U1)%nat -> (4<=U1)%nat -> (1<=K1)%nat -> 8192*l^8*(1*cfL (dlam e1) U1 K1)<=B ->
 lin3ex6_wave.carried ka (S i) W1 ->
 (12+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1 /\
 (forall B1, 1<=B1 -> 8192*l^8*(B1*cfL (dlam e1) 4 1)<=B ->
    1024*B1*(cfL (dlam e1) 4 1*W1)<=(dlam e1-1)*(4^Z.of_nat (PL ka (S (S i))))^4).
Proof.
 intros e e1 P l W1 K6 I R Sm HK1 HU4 HK0 Cor D1 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3ex6u_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3h63_point.next_point ka i cl h kc jc kk a b w W x U K 4 (rowList e (x 0%nat) 5) G U1 K1 B) as T.
 cbv zeta in T. fold e e1 P l in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W1 in T.
 assert (Ri:rich P G) by (unfold rich,G;(clear - P e; lia)).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. (clear - P e; lia). }
 destruct (T K6 I R Sm HK1 Cor D1 (lin3ex6u_c_h50_bridge.ladder_list e W x U K R 4) ltac:((clear; lia)) ltac:(clear - HU;lia) ltac:((clear - HK; lia)) Ri G0)
   as (R1 & Pt).
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3ex6_next.widths_wide ka (S i) K6 ltac:((clear - I; lia))) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:((clear - K6; lia)) ltac:((clear - Wa; lia))). }
 assert (R1':rowRect e1 W1 (childClock e (x 0%nat)) U1 K1).
 { apply (rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
   exact (lin3h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:((clear - HU HU4; lia)) ltac:((clear - HK HU4; lia))). }
 split;[exact R1'|].
 intros B1 HB1 HB.
 pose proof (lin3ex6u_c_h50_bridge.ladder_list e1 W1 _ U1 K1 R1' 4) as L1.
 pose proof (lin3ex6u_c_h50_bridge.list_length e1 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e1 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B1 ltac:((clear; lia)) HU4 HK0 HB1 HB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Section Chain.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Local Notation rowT := (lin3i27_rect.rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Local Notation WT := (lin3i27_rect.WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0).
Local Notation XT := (lin3i27_rect.XT ka i0 cl h0 kc0 jc0 kk0 fa fb fw x0).
Local Notation row_shape := (lin3i27_rect.row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Definition rectInv (j:nat) : Prop :=
 rowRect (rowT j) (WT j) (XT j) (Uf j) (Kf j) /\
 1024*Bf j*(cfL (dlam (rowT j)) 4 1*WT j)<=(dlam (rowT j)-1)*(4^Z.of_nat (PL ka (S (i0+j))))^4.
Definition stepOK (j:nat) : Prop :=
 (Kf (S j)<=Uf (S j))%nat /\ (4<=Uf (S j))%nat /\ (1<=Kf (S j))%nat /\
 (16+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat /\ 1<=Bf (S j) /\
 8192*dlam (rowT j)^8*(1*cfL (dlam (rowT (S j))) (Uf (S j)) (Kf (S j)))<=Bf j /\
 8192*dlam (rowT j)^8*(Bf (S j)*cfL (dlam (rowT (S j))) 4 1)<=Bf j.
Theorem tower_chain J :
 (6<=ka)%nat -> (2<=i0)%nat -> (i0+J<=200+ka)%nat -> rectInv 0 ->
 (forall j, (j<J)%nat -> stepOK j) -> lin3ex6_wave.carried ka i0 W0 ->
 forall j, (j<=J)%nat -> rectInv j.
Proof.
 intros K6 I0 IJ B0 St Dv. induction j as [|j IH];intro Hj;[exact B0|].
 destruct (IH ltac:(lia)) as (R & Sm).
 destruct (St j ltac:(lia)) as (HK1 & HU4 & HK0 & HU & HK & HB1 & Cor & Hand).
 destruct (row_shape j) as (c & h & a & b & w & E).
 pose proof (lin3ex6_next.carried_chain ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 K6 Dv (S j)) as D1. rewrite Nat.add_succ_r in D1. cbn [lin3i27_rect.WT] in D1.
 pose proof (next_clock ka (i0+j) c h a b w (fa j) (fb j) (fw j) (WT j) (XT j) (Uf j) (Kf j) (Uf (S j)) (Kf (S j)) (Bf j)) as T.
 cbv zeta in T. rewrite <-E in T.
 change (towerD ka (S (i0+j)) (fa j) (fb j) (fw j)) with (rowT (S j)) in T.
 destruct (T K6 ltac:(clear - Hj I0 IJ;lia) R Sm HK1 HU4 HK0 Cor D1 ltac:(clear - HU;lia) HK) as (R1 & Nx).
 unfold rectInv. rewrite Nat.add_succ_r. split;[exact R1|exact (Nx (Bf (S j)) HB1 Hand)].
Qed.
End Chain.
End lin3ex6u_c_i27_rect.

Module lin3ex6u_c_x06_w_i31_base.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e34_tr lin3h17_e546_gate lin3e525_tick
 lin3h22_values lin3e302_pure lin3e38_lvl lin3h32_band lin3h32_line lin3e267_class lin3h36_four lin3i31_slack lin3i31_base.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Theorem four_base ka w a b w' c0 x U3 K3 U' U5 K5 B :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e W x U3 K3 -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
 (16+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat -> (K5<=U5)%nat -> (4<=U5)%nat -> (1<=K5)%nat -> 1<=B ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) U5 K5*(cfL (lamT 2) 4 1*c0)))<=wt U' ->
 2^40*lamT 2^8*(B*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*c0)))<=wt U' ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5 /\
 1024*B*(cfL (lamT 3) 4 1*W5)<=(lamT 3-1)*(4^Z.of_nat (PL ka 3))^4.
Proof.
 intros e e5 P W W5 K HU HU9 R C0 D0 H3 HK3 HK5 HU4 HK1 HB Top TopB.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3ex6u_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3h63_point.four_point ka w a b w' c0 x U3 K3 4 (rowList e (x 0%nat) 5) G U' U5 K5) as T.
 cbv zeta in T. fold e e5 P W in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W5 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. clear - P e;lia. }
 destruct (T K HU HU9 R C0 D0 (lin3ex6u_c_h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(clear;lia) ltac:(clear - H3;lia) ltac:(clear - HK3;lia) Ri G0 HK5 Top)
   as (R1 & Pt).
 assert (R1':rowRect e5 W5 (childClock e (x 0%nat)) U5 K5).
 { apply (lin3h53_three.rect_ext _ _ _ _ _ _ R1). intros m Hm.
   exact (lin3h52_entry.xin_clock e W x U3 K3 R 0%nat m G ltac:(clear - H3 Hm;lia) ltac:(clear - HK3 Hm;lia)). }
 split;[exact R1'|].
 pose proof (lin3ex6u_c_h50_bridge.ladder_list e5 W5 _ U5 K5 R1' 4) as L1.
 pose proof (lin3ex6u_c_h50_bridge.list_length e5 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e5 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B ltac:(clear;lia) HU4 HK1 HB TopB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Theorem tower_rows ka w J U' (x:nat->Z) :
 let e:=e4 ka w in
 let W5:=factor (dP e) (lamT 2)*(cfL (lamT 2) 4 1*W4 ka (coefAt 4 1)) in
 (9<=ka)%nat -> (J<=190+ka)%nat -> (19*4^(S (S J))<=U')%nat ->
 RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e (W4 ka (coefAt 4 1)) x (UfG (S J) 0) (KfG (S J) 0) ->
 forall j, (j<=J)%nat ->
 lin3ex6u_c_i27_rect.rectInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfG J) (KfG J) (BfG J) j.
Proof.
 intros e W5 K HJ HU RL1 RL2 R3.
 pose proof (pow4_one J) as P1.
 assert (E1:(4^(S J-0)=4*4^J)%nat) by (rewrite Nat.sub_0_r;apply Nat.pow_succ_r').
 assert (E0:(4^(J-0)=4^J)%nat) by (rewrite Nat.sub_0_r;reflexivity).
 destruct (four_base ka w 0 0 0 (coefAt 4 1) x (UfG (S J) 0) (KfG (S J) 0) U' (UfG J 0) (KfG J 0) (BfG J 0)
   K RL1 RL2 R3 (Z.lt_le_incl _ _ (coef_pos 4 1)) (lin3x34_cap.deep_unit 4 1 ltac:(clear;lia) ltac:(clear;lia))
   ltac:(unfold UfG;rewrite E1,E0;(clear - P1;lia)) ltac:(unfold UfG,KfG;rewrite E1,E0;(clear - P1;lia))
   ltac:(unfold UfG,KfG;rewrite E0;(clear - E0 P1;lia)) ltac:(unfold UfG;rewrite E0;(clear - P1;lia)) ltac:(unfold KfG;rewrite E0;(clear - P1;lia))
   (bf_one J 0) (root_corner J U' HU) (root_slack J U' HU)) as (R4 & Sm).
 apply (lin3ex6u_c_i27_rect.tower_chain ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfG J) (KfG J) (BfG J) J ltac:(clear - K;lia) ltac:(clear;lia) ltac:(clear - HJ;lia)).
 - split;[exact R4|exact Sm].
 - intros j Hj. exact (step_ok ka _ _ _ _ _ _ _ _ J j Hj).
 - exact (lin3ex6_next.carried_first ka w ltac:(lia)).
Qed.
End lin3ex6u_c_x06_w_i31_base.

Module lin3i31_tower.
Import lin3e83_law Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e532_budget lin3e93_sweep lin3e92_crossz lin3e41_tow lin3e226_space
 lin3h30_ladder lin3e39_inst lin3e20_zone lin3e223_place lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3h32_line lin3e267_law lin3h32_rows lin3h36_four lin3h41_four lin3i25_sizes lin3i25_band lin3i27_grow lin3i27_rect
 lin3h57_corner lin3i31_slack lin3i31_base lin3i31_line.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Definition dscG (ka i:nat) : ldat := match i with 0%nat => e4 ka 0 | S j => rowG ka j end.
Lemma root_three t U' : (1<=t)%nat -> (76*t<=U')%nat ->
 cfL (lamT 2) (18*t-6) (9*t)*coefAt 4 1<=wt U'.
Proof.
 intros T HU. pose proof (lin3h41_four.lam_low 2) as L4.
 pose proof (p2_cf _ _ (lamT 2) (18*t-6) (9*t) ltac:(lia) p2_lam4 ltac:(lia)) as F.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (under_wt _ _ (2*1) (4*t) 4 _ _ F F2 ltac:(lia)) as Y.
 apply (Z.le_trans _ _ _ Y). apply wt_mono. lia.
Qed.
Lemma rowP_PL ka a J : rowP (PL ka a) J=PL ka (J+a).
Proof. induction J as [|J IH];[reflexivity|]. cbn [rowP]. rewrite IH. reflexivity. Qed.
Lemma row_size ka j : dP (rowG ka j)=PL ka (S (S (S (S j)))).
Proof. destruct j;reflexivity. Qed.
Local Opaque lin3h22_values.amountAt.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation x4 := (childClock (e4 (level n) 0) (x3 0%nat)).
Lemma clock_eq j :
 XT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x4 j
 =childClock (lowD d2 (dscG ka) (S j)) (lowR n d2 (dscG ka) (S j)).
Proof.
 induction j as [|j IH].
 - reflexivity.
 - cbn [XT]. rewrite IH. reflexivity.
Qed.
End Rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Theorem three_window ka : (9<=ka)%nat -> liftsAt ka ->
 rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (18*4^(ka-6)-6) (9*4^(ka-6)).
Proof.
 intros K Lf. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 apply (lin3h53_three.three_clock ka 0 (72*4^(ka-6)-6) (36*4^(ka-6)) _ _ (76*4^(ka-6)) K).
 - apply (lin3i31_line.root_window ka _ K). lia.
 - apply (lin3i31_line.root_window ka _ K). lia.
 - exact Lf.
 - exact (lin3i31_line.two_window ka 17 17 0 K).
 - lia.
 - lia.
 - lia.
 - apply root_three;lia.
Qed.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation clock_eq := (lin3i31_tower.clock_eq n kc jc kk).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Theorem tower_ok m : (9<=ka)%nat -> liftsAt ka -> (m<=ka-6)%nat ->
 lin3ex6u_c_i27_grow.towerOK n d2 (dscG ka) m.
Proof.
 intros K Lf Hm.
 set (M:=(ka-6)%nat). assert (EM:M=S (M-1)) by (unfold M;lia).
 pose proof (three_window ka K Lf) as R3. fold M in R3.
 assert (R3':rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) x3 (UfG (S (M-1)) 0) (KfG (S (M-1)) 0)).
 { unfold UfG,KfG. rewrite Nat.sub_0_r,<-EM. exact R3. }
 assert (RL1:RL ka (4*(19*4^(S (S (M-1))))+24)).
 { apply (lin3i31_line.root_window ka _ K). rewrite <-EM,Nat.pow_succ_r'. fold M. lia. }
 assert (RL2:RL ka (4*(19*4^(S (S (M-1)))+9)+24)).
 { apply (lin3i31_line.root_window ka _ K). rewrite <-EM,Nat.pow_succ_r'. fold M. lia. }
 pose proof (lin3ex6u_c_x06_w_i31_base.tower_rows ka 0 (M-1) (19*4^(S (S (M-1)))) x3 K ltac:(unfold M;lia) (le_n _) RL1 RL2 R3') as TR.
 cbv zeta in TR.
 apply (lin3ex6u_c_i27_grow.tower_rects n d2 (dscG ka) m
   (fun i=>match i with 0%nat => W4 ka (coefAt 4 1)
    | S i' => WT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5 i' end)
   (UfG M) (KfG M)).
 intros i c E. pose proof (Nat.pow_nonzero 4 c ltac:(lia)) as Pc.
 assert (EP:(4^(M-i)=4^c*4^(M-i-c))%nat) by (rewrite <-Nat.pow_add_r;f_equal;lia).
 pose proof (Nat.pow_nonzero 4 (M-i-c) ltac:(lia)) as Pd.
 assert (SZ:(12*4^c<=UfG M i /\ 6*4^c<=KfG M i)%nat) by (unfold UfG,KfG;rewrite EP;nia).
 destruct i as [|i].
 - split;[reflexivity|]. split;[|exact SZ].
   cbn [lowD lowR]. unfold UfG,KfG. rewrite Nat.sub_0_r. exact R3.
 - split.
   { cbn [dscG]. rewrite row_size. change (Pnx (lin3e223_place.upperP ka)) with (PL ka 2). rewrite rowP_PL. f_equal. lia. }
   split;[|exact SZ].
   destruct (TR i ltac:(lia)) as (R & _). rewrite clock_eq in R.
   replace (UfG M (S i)) with (UfG (M-1) i) by (unfold UfG;f_equal;f_equal;f_equal;lia).
   replace (KfG M (S i)) with (KfG (M-1) i) by (unfold KfG;f_equal;f_equal;lia).
   exact R.
Qed.
End Rows.
End lin3i31_tower.
