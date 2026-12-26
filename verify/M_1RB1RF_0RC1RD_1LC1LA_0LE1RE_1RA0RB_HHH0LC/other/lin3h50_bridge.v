From L3 Require lin3e229_hit lin3e27_geo lin3e288_reserve lin3e34_tr lin3e39_link lin3e41_tow lin3e530_ledger lin3e537_cross lin3e566_core lin3e570_row lin3e570_slots lin3e582_route lin3e583_block lin3e583_four lin3e93_sweep lin3h22_general lin3h32_line lin3h42_rect.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e537_cross lin3e530_ledger lin3e34_tr lin3e27_geo lin3h22_general lin3e39_link lin3h32_line lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e582_route lin3h42_rect lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e530_ledger lin3e566_core.
Local Open Scope Z_scope.
Lemma vL_step l k r : vL l k (scG l k r)=l*vL l k r.
Proof. unfold vL,scG. ring. Qed.
Lemma vL_input l k r u : vL l k (inputAt l k r u)=l^Z.of_nat u*vL l k r.
Proof.
 induction u as [|u IH];[change (inputAt l k r 0) with r;change (l^Z.of_nat 0) with 1;ring|].
 change (inputAt l k r (S u)) with (scG l k (inputAt l k r u)).
 rewrite vL_step,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma vL_inj l k a b : 2<=l -> vL l k a=vL l k b -> a=b.
Proof. unfold vL. intros L E. nia. Qed.
Section Bridge.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : rowRect e W x U K.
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
 apply (ladder_okR e W U K Htest u _ 0 (ladder_list u));rewrite ?list_length;[|lia|lia].
 pose proof (half_le (S u)). lia.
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
 apply (ladder_okR e W U K Htest u _ 0 (ladder_tags u (S (u/2)) 0 ltac:(pose proof (half_le u);lia)));
  rewrite ?length_map,?length_seq;[|lia|lia].
 pose proof (half_le u). lia.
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
 assert (D6:((2*m+2)/2=m+1)%nat) by (replace (2*m+2)%nat with ((m+1)*2)%nat by lia;apply Nat.div_mul;lia).
 assert (D7:((2*m+3)/2=m+1)%nat) by (symmetry;apply (Nat.div_unique _ _ _ 1);lia).
 pose proof (price_mass (2*m+2)) as Mb. rewrite D6 in Mb.
 pose proof (price_mass (2*m+3)) as Mc. rewrite D7 in Mc.
 pose proof (Hin 0%nat ltac:(lia)) as M0. pose proof (Htest 0%nat 0%nat r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite cf_zero;exact M0)) as ((B0 & B1) & _).
 assert (L0:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (rect_carry e W x U K (2*m+3) (rowList e r (2*m+4)) G 0 (rowPrice e r (2*m+2)) (rowPrice e r (2*m+3))
   (2*m+2) (m+1) (2*m+3) (m+1) R) as C. cbv zeta in C.
 rewrite (rect_input (S (2*m+3)) ltac:(lia)) in C.
 replace (S (2*m+3)) with (2*m+4)%nat in C by lia.
 rewrite list_length,D2 in C.
 destruct (C (ladder_list_at (2*m+3) (2*m+4) ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia) Ri Mb Mc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(apply cf_order;lia)) as ((_ & _ & (Ro & _)) & Y0 & Y1 & _).
 pose proof (proj1 (price_position e r (2*m+4) ltac:(lia))) as PP.
 rewrite PP in Ro. rewrite ?PP in Y0. rewrite ?PP in Y1.
 unfold n,feeAt.
 replace (2*m+1+3)%nat with (2*m+4)%nat by lia.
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
