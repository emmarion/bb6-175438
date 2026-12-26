From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e226_space lin3e233_train lin3e242_limit lin3e35_kap lin3e371_end lin3e41_tow lin3e42_fast lin3e508_dist lin3e520_gaps lin3e521_scale lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e572_start lin3e583_block lin3e583_four lin3e93_sweep lin3h09_side lin3h12_join lin3h17_e512_turn lin3h18_cycle lin3h22_values lin3h42_rect lin3h50_bridge lin3h52_chain lin3h53_stack lin3h56_stack lin3i25_band lin3i25_sizes lin3i27_life lin3r_rules.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e93_sweep lin3h09_side lin3e560_gap lin3e233_train lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e242_limit lin3e520_gaps lin3e226_space lin3h12_join lin3e537_cross lin3e508_dist lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h22_values lin3e213_train lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h42_rect lin3e583_four lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h50_bridge lin3h53_stack lin3h56_stack lin3i25_sizes lin3i25_band lin3i27_life.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3h42_rect.rowRect.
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
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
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
Theorem tower_rects (m:nat) (Wt:nat->Z) (Ut Kt:nat->nat) :
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\
    rowRect (dsc i) (Wt i) (childClock (lowD i) (lowR i)) (Ut i) (Kt i) /\
    12*4^c<=Ut i /\ 6*4^c<=Kt i) ->
 towerOK m.
Proof.
 intro H. split.
 - intros i c E. destruct (H i c E) as (EP & R & HU & HK). pose proof (pow4_pos c) as Pc.
   rewrite (baseT_low i). split;[exact EP|]. split;[exact (proj1 (proj2 R))|]. split.
   + intros j Hj. exact (lin3h50_bridge.rect_paid _ _ _ _ _ R j ltac:(lia) ltac:(lia)).
   + intros u Hu. symmetry. apply (lin3h50_bridge.rect_input _ _ _ _ _ R u).
     rewrite (Nat.pow_succ_r' 4 c) in Hu. lia.
 - destruct (H m 0 ltac:(lia)) as (_ & R & HU & HK). change (4^0) with 1 in HU,HK. rewrite (baseT_low m). split.
   + exact (lin3h50_bridge.rect_lone _ _ _ _ _ R).
   + exact (lin3h50_bridge.rect_bill _ _ _ _ _ R ltac:(lia) ltac:(lia)).
Qed.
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
Theorem irr_grow FbN tail m y (mid:Q*tape) :
 lineOK n d2 W U K (3*4^m-3) (9*4^m) -> towerOK m -> S m+5<=5*P0K ka ->
 (38*p4 (farX e C (S (S m)))<=Z.of_nat y)%Z ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrGrown FbN tail (S m) g dst /\
  (Z.of_nat y-24*p4 (farX e C (S (S m)))<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros L T HJ Pay (z & y0 & v & Far & O & St & NS & Rd).
 pose proof (proj1 (level_rows n (S m) HJ)) as Sp.
 destruct T as (T & LA & IB). pose proof (conj T (conj LA IB)) as T'.
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 9=9*4^m) by (rewrite rows_cnt;lia).
 pose proof (far_life e C (S m) p Ep) as EF. rewrite <-EP in EF.
 destruct L as (K7 & Yg & Room & Lim & EP2 & R & HU & HK).
 destruct (irr_life n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Yg (conj Room (conj Lim (conj EP2 (conj R (conj HU HK))))))))
   Rd O St (tower_linked m T' m 0 ltac:(lia)) (tower_bottom m T' EP2)
   ltac:(rewrite EN;exact (tower_clock m T')) RA Sp LA IB (Pay0 0 ltac:(lia)) NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & u & g & dst & Run & Far2 & O2 & St2 & NS2 & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 pose proof (rows_moved m 0) as RM. change (0+m) with m in RM. rewrite RM in St2.
 rewrite EP in St2,NS2. change (Pnx (rowP C (S m))) with (rowP C (S (S m))) in St2,NS2.
 pose proof (pow4_pos m) as Pm.
 assert (Eh:3*4^m-3+9*4^m=3*4^S m-3) by (rewrite (Nat.pow_succ_r' 4 m);lia).
 assert (ED:2*S (thirdDate (3*4^m-3))+2+8*(9*4^m)=2*S (thirdDate (3*4^S m-3))+2)
   by (rewrite <-Eh;unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in Far2,Rd2.
 exists g,dst. split;[exact Run|]. split;[|exact (conj Lo Hi)].
 exists w,y1,u. exact (conj Far2 (conj O2 (conj St2 (conj NS2 Rd2)))).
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
Theorem irr_grow_run FbN tail res f k : forall m y (mid:Q*tape),
 (forall j, m<=j<m+k -> lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) -> m+k+5<=5*P0K ka ->
 creditAt res e f -> farX e C (S (m+k))+3<=res -> gapOK f m y ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrGrown FbN tail (m+k) g dst /\ gapOK f (m+k) g.
Proof.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 induction k as [|k IH];intros m y mid H HJ Cr Rs (Lo & Hi) G.
 - rewrite Nat.add_0_r. exists y,mid. split;[apply evstep_refl|]. exact (conj G (conj Lo Hi)).
 - destruct (H m ltac:(lia)) as (L & T).
   pose proof (farX_up e C (S m) ltac:(lia)) as Up.
   pose proof (farX_le e C (S (S m)) k ltac:(lia)) as Le.
   replace (S (S m)+k) with (S (m+S k)) in Le by lia.
   assert (X0:exitSize n<=farX e C (S m)).
   { rewrite (farX_step e C (S m) ltac:(lia)). pose proof (farE_low e C (S m)). lia. }
   destruct (pay_step res f _ _ y X0 Up ltac:(lia) Cr Lo) as (PS & PS2).
   pose proof (lin3e508_dist.quad_pos (farX e C (S (S m)))) as PP.
   destruct (irr_grow FbN tail m y mid L T ltac:(lia) ltac:(lia) G) as (g & c1 & Run1 & G1 & Lo1 & Hi1).
   destruct (IH (S m) g c1 ltac:(intros j Hj;apply H;lia) ltac:(lia) Cr
     ltac:(replace (S m+k) with (m+S k) by lia;exact Rs) ltac:(split;lia) G1) as (g2 & dst & Run2 & G2 & GO).
   replace (S m+k) with (m+S k) in G2,GO by lia.
   exists g2,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact (conj G2 GO)].
Qed.
Theorem irr_touch_top FbN tail m y (mid:Q*tape) :
 lineOK n d2 W U K (3*4^m-3) (4^m) -> towerOK m -> S m+5<=5*P0K ka ->
 (38*p4 (farE e C (S (S m)))<=Z.of_nat y)%Z ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail m g dst /\
  (Z.of_nat y-24*p4 (farE e C (S (S m)))<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros L T HJ Pay (z & y0 & v & Far & O & St & NS & Rd).
 pose proof (proj1 (level_rows n (S m) HJ)) as Sp.
 destruct T as (T & LA & IB). pose proof (conj T (conj LA IB)) as T'.
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 1=4^m) by (rewrite rows_cnt;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. rewrite <-EP in EF.
 pose proof (pow4_pos m) as Pm.
 destruct L as (K7 & Yg & Room & Lim & EP2 & R & HU & HK).
 destruct (irr_touch n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Yg (conj Room (conj Lim (conj EP2 (conj R (conj HU HK))))))))
   Rd O St (linkedC_less _ _ _ _ 9 1 ltac:(lia) (tower_linked m T' m 0 ltac:(lia))) (tower_bottom m T' EP2)
   ltac:(rewrite EN;intros i Hi;apply (tower_clock m T');lia) RA Sp LA NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & g & dst & Run & Far2 & O2 & St2 & Pr & Pres & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 assert (EH:dbHeight (dP (dsc m)) p=farE e C (S (S m))-1).
 { rewrite <-EF. unfold dbHeight,lin3e371_end.endHeight,lin3e242_limit.finalSize. lia. }
 rewrite EH in Pr.
 assert (ED:2*S (thirdDate (3*4^m-3))+2+8*4^m=2*S (thirdDate (3*4^m-3+4^m))+2) by (unfold thirdDate;lia).
 rewrite ED in Far2,Rd2.
 exists g,dst. split;[exact Run|]. split;[|exact (conj Lo Hi)].
 exists w,y1. eexists. exact (conj Far2 (conj O2 (conj St2 (conj Pr (conj Pres Rd2))))).
Qed.
Theorem irr_growth FbN tail res f m0 y (mid:Q*tape) :
 let M:=ka-6 in
 m0<=M -> (forall j, m0<=j<M -> lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) ->
 lineOK n d2 W U K (3*4^M-3) (4^M) -> towerOK M -> ka<=5*P0K ka ->
 creditAt res e f -> irrBand n res -> gapOK f m0 y ->
 irrGrown FbN tail m0 y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail M g dst /\
  (Z.of_nat f-32*p4 (farE e C (ka-4))<=Z.of_nat g)%Z /\ g<=f.
Proof.
 intros M HM H LM TM HP Cr Band GO G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 assert (K7:7<=ka) by exact (proj1 (proj1 LM)).
 assert (EM:ka-4=S (S M)) by (unfold M;lia).
 unfold irrBand in Band. rewrite EM in Band. rewrite EM.
 pose proof (farE_step e C (S M) ltac:(lia)) as FS. pose proof (farX_step e C (S M) ltac:(lia)) as XS.
 destruct (irr_grow_run FbN tail res f (M-m0) m0 y mid
   ltac:(intros j Hj;apply H;lia) ltac:(unfold M;lia) Cr
   ltac:(replace (m0+(M-m0)) with M by lia;lia) GO G) as (g1 & c1 & Run1 & G1 & (Lo1 & Hi1)).
 replace (m0+(M-m0)) with M in G1,Lo1 by lia.
 assert (X0:exitSize n<=farX e C (S M)) by (pose proof (farE_low e C (S M));lia).
 destruct (pay_step res f _ (farE e C (S (S M))) g1 X0 ltac:(lia) Band Cr Lo1) as (PS & PS2).
 destruct (irr_touch_top FbN tail M g1 c1 LM TM ltac:(unfold M;lia) PS G1) as (g & dst & Run2 & G2 & Lo & Hi).
 exists g,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact G2|]. lia.
Qed.
End Tower.
