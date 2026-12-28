(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e122_to_i44_rear e131_to_f79_base e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit
 e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e39_to_w48_pow e415_to_e415_join
 e445_to_i49_final e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate e556_to_i44_tape e702_to_xd9_head e768_to_ya5_kstop
 e772_bounds_to_bounds e9_to_e16_pi exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h95_to_xx3_read.
From L3 Require lin3yb1_mnum.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xb1_scan.
Import lin3e41_tow lin3e570_row lin3e257_measured lin3e9_unit lin3e323_land lin3e594_prefix lin3e664_solid lin3e525_tick lin3e34_tr lin3e530_ledger
 lin3e259_index lin3e573_order.
Local Opaque lin3h15_e504_hist.due AP.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation bottom_landL := lin3x08_tick.bottom_landL.
Definition mergePriceL (b:lin3h15_base.Line) k C :=
 let d:=lowD k 3 in let x:=valueAt d (dueL b k 0) C (markerAt 2 C) in
 C mod 2=1 /\ lin3v12_mid.mergesAt d x /\ (x<=AP (dP d))%Z.
Lemma mid_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> mergePriceL b k C ->
 lin3v12_mid.midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Odd & Mg & XA). destruct (lin3h70_root.bottom_readyL b k (ltac:(clear - K;lia))) as [V _]. fold d r in V.
 destruct (lin3e669_scan.scan_core d r C V (proj2 (proj2 (proj2 (proj2 (bottom_ledger k 3 ltac:(lia)))))) Odd (fun i I N=>bottom_landL b k C C i K F (le_n _) I N) XA)
   as ((D & Reg & Gap & T & X0) & LP & R). fold m P a rs in T,X0,LP,R.
 split;[|exact (conj LP R)]. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact T|]. fold P a rs. rewrite LP in *.
 split;[exact X0|]. split;[exact Mg|]. unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
Qed.
End lin3xb1_scan.

Module lin3xf3_root.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e34_tr lin3h15_e505_step lin3h15_e505_pay
 lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lowD3 k := (lin3e257_measured.lowD k 3).
Section Third.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+3).
Local Notation row := (@lin3h16_e512_turn.lastRow true ka (DL+2) (rfd DL)).
Local Notation d0 := (lowD3 ka).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation fee := (@lin3h16_e507_seq.fee true ka (DL+2)).
Local Notation word := (@lin3h16_e512_turn.far true ka (DL+2) (rfd DL)).
Local Notation xC := (@lin3h15_e505_pay.exitPay true ka CR (S (S (DL+2)))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Lemma third_row : @lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) 3=row.
Proof.
 unfold lin3h16_e512_turn.lastRow. cbn [lin3x03_quiet.quietRow].
 replace (S (S (2*(DL+2)))) with (2*(DL+2)+2) by (clear;lia). replace (S (2*(DL+2))) with (2*(DL+2)+1) by (clear;lia). reflexivity.
Qed.
Lemma third_mark : markerAt 2 CR=S (S (DL+2)) /\ markerAt 2 (S CR)=S (S (DL+2)).
Proof.
 split;unfold lin3e259_index.markerAt;symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 1)];clear;lia.
Qed.
Lemma third_gap : (0<=lin3e230_cost.thirdGap up word)%Z.
Proof.
 pose proof (@lin3xf3_amount.over_thirdL true ka (S m) ltac:(clear - K;lia) ltac:(apply Lim;clear;lia)) as H.
 replace (2*S (S m)+2) with (DL+2) in H by (clear;lia). replace (2*S m+2) with DL in H by (clear;lia). exact H.
Qed.
Lemma third_line w : lin3e34_tr.lvOf up (@lin3h15_e504_class.writes true ka (S CR) (S (S (DL+2))),(Z.to_N (lin3e257_div.token up xC fee)-2)%N,@None N,@None N)::w=
 @lin3h15_e505_step.line true ka (S CR) (startRow (S (S (DL+2))) (rfd (DL+2))) w.
Proof. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,startRow,lin3h17_e512_turn.refund,lin3h16_e512_range.payout. reflexivity. Qed.
Lemma third_seen G a b z : @lin3h15_e505_step.line true ka CR (S (S (DL+2)),G,a,b) z=lin3e34_tr.lvOf up (@lin3h15_e504_class.writes true ka CR (S (S (DL+2))),G,a,b)::z.
Proof. reflexivity. Qed.
Lemma third_price : valueAt d0 r0 CR (S (S (DL+2)))=xC.
Proof.
 assert (CX:lin3e570_row.rowIn d0 r0 CR=@lin3h15_e504_hist.due true ka CR) by (apply lin3h70_root.bottom_cashL;clear - K;lia).
 unfold lin3h15_e505_pay.exitPay. rewrite <-CX. reflexivity.
Qed.
End Third.
Definition thirdRow (n m:nat) : lin3e257_budget.fields := startRow (S (S (2*m+4+2))) (@lin3h17_e512_turn.refund true (level n) (2*m+4+2)).
End lin3xf3_root.

Module lin3xf3_guard.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3h15_e504_hist lin3e20_zone lin3e34_tr.
Local Open Scope nat_scope.
Section Line.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (ltac:(clear - K;lia))))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K))) x).
Qed.
End Line.
End lin3xf3_guard.

Module lin3xf3_num.
(* A date identity for the cut rows of the line. *)
Local Open Scope bool_scope. Local Open Scope Z_scope.
Lemma Dt m : (2*(2*m+4+2)+3)%nat=lin3x03_mid.cutDate m 3. Proof. unfold lin3x03_mid.cutDate. lia. Qed.
End lin3xf3_num.

Module lin3xv7_slot.
(* At C = 3 mod 4 below the threshold, the root ends in one gap.
   The bound on the token is just enough to read that gap. *)
Import Individual62 lin3e20_zone lin3e27_law lin3e38_sz lin3e42_fast lin3e257_div lin3e271_full lin3e722_price lin3e105_skel lin3e724_tok lin3e93_sweep
 lin3e223_place lin3e669_origin lin3e671_law lin3e259_index lin3e720_land lin3e668_law lin3e505_pay lin3e557_fields lin3e714_train lin3e549_second
 lin3e549_bounds lin3e507_seq lin3e38_k2.
Local Open Scope Z_scope.
Local Opaque p4 lin3e671_law.rootDate.
Theorem edge_token P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x -> x mod 4=3 -> 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 let v:=token P x (train_cost P b c)-2 in p4 P<=v<=64*p4 (Pnx P) /\ v mod 4=3.
Proof.
 intros R M B C X0 S0 X v. pose proof (A_big P (proj1 R)) as A. destruct (token_line P b c x R M B C ltac:(lia) S0) as (T & U & D). fold v in T,U,D.
 split;[|exact D]. split;[|pose proof (next_square P);lia]. rewrite p4_eq. pose proof (proj1 (proj1 R)) as P0. revert T. set (a:=4^Z.of_nat P) in *. clearbody a v. clear - A X X0 P0. intro T.
 assert (H:1024*(a*(a*a))*(11520*Z.of_nat P)<=1024*(a*(a*a))*(22528*a-3840*x-960)) by (apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (W1:a<=(a*a)*Z.of_nat P) by (rewrite <-(Z.mul_1_r a) at 1;rewrite <-Z.mul_assoc;apply Z.mul_le_mono_nonneg_l;lia).
 assert (W2:1000000*((a*a)*Z.of_nat P)<=a*((a*a)*Z.of_nat P)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (W3:(a*a)*1<=(a*a)*Z.of_nat P) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
(* the same as a gap of the tape *)
Theorem edge_gap P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x -> x mod 4=3 -> 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 let G:=lin3e768_pass.backGap P x (train_cost P b c) in rN G=3%nat /\ p4 P<=Z.of_N G<=64*p4 (Pnx P).
Proof.
 intros R M B C X0 S0 W G. destruct (edge_token P b c x R M B C X0 S0 W) as (Gb & Gm). pose proof (lin3f27_link.p4_nonneg P) as N0.
 assert (E:Z.of_N G=token P x (train_cost P b c)-2) by (unfold G,lin3e768_pass.backGap;lia). split;[|rewrite E;exact Gb].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite E. exact Gm.
Qed.
(* the slot itself: one gap G, X <= G <= 64 * 4^(Pnx P), G = 3 mod 4 *)
Import lin3r_rules lin3b2_rle lin3i03_meter.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Theorem slot_edge k : 6<=k -> rootDate k mod 4=3 -> (0<=contact k)%Z -> (contact k mod 4=3)%Z -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z ->
 exists m G,lin3e720_land.slots k (S (rootDate k))=(m,G,None,None) /\ rN G=3 /\ (p4 (upperP k)<=Z.of_N G<=64*p4 (Pnx (upperP k)))%Z.
Proof.
 intros K M X0 X3 W. set (C:=rootDate k) in *. pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F. pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 pose proof (lin3x05_carry.slots_next k C L12 M) as Sl. cbv zeta in Sl. set (u:=S (finalCall C)) in *. set (e:=rootAge u).
 pose proof (lin3x05_carry.call_date C L12 M) as CD. fold u in CD.
 assert (EC:C=2*e+3) by (rewrite CD;unfold callDate,e,rootAge;lia).
 assert (Mk:S (S e)=mk2 C) by (rewrite EC;unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);(clear - e;lia)).
 pose proof (lin3x05_carry.over_token k u ltac:(lia)) as T. cbv zeta in T. fold e in T. rewrite <-CD,Mk in T.
 assert (Xe:exitPay k C (mk2 C)=contact k) by (unfold lin3x05_guard.contact,lin3h15_e505_pay.exitPay;rewrite <-(bottom_cash k C ltac:(clear - K;lia));reflexivity).
 rewrite Xe in T.
 assert (Eb:earlyPrice (upperP k) (exitPay k (2*e+1) (S e))).
 { replace (S e) with (mk2 (2*e+1)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 0);lia). exact (earlier k C (2*e+1) (lin3r_rules.le_4_6 _ K) F ltac:(unfold e,rootAge;(clear - C u;lia)) ltac:(clear - C EC e;lia)). }
 assert (Ec:earlyPrice (upperP k) (exitPay k (2*e+2) (S e))).
 { replace (S e) with (mk2 (2*e+2)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 1);lia).
   exact (earlier k C (2*e+2) (lin3r_rules.le_4_6 _ K) F ltac:(unfold e,rootAge;clear;lia) ltac:(clear - EC;lia)). }
 assert (P4:upperP k mod 4=0) by (apply Nat.Lcm0.mod_divide;exists (lin3e35_kap.PK k+2);unfold upperP,Pnx;lia).
 destruct (edge_token (upperP k) _ _ (contact k) (regA_PL k 1 ltac:(lia)) P4 Eb Ec X0 X3 W) as (Bd & V3).
 change (train_cost (upperP k) (exitPay k (2*e+1) (S e)) (exitPay k (2*e+2) (S e))) with (fee k e) in Bd,V3.
 replace (token (upperP k) (contact k) (fee k e)-2)%Z with (normalGap k (S u)) in Bd,V3 by (clear - T;lia).
 pose proof (lin3f27_link.p4_nonneg (upperP k)) as N0.
 do 2 eexists. split;[exact Sl|]. split;[|rewrite Z2N.id by lia;exact Bd].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by lia. exact V3.
Qed.
(* one gap read by the pass *)
Lemma read_gap P G y s : 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (lin3f27_link.FE,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros L G3 Gb Y Lim H. exact (lin3xx3_fit.gap_step 1 9 P G y s ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) L G3 Gb Y ltac:(lia) H).
Qed.
End lin3xv7_slot.

Module lin3xy3_scan.
Import lin3e223_place lin3e41_tow lin3e570_row lin3e257_budget lin3e42_fast lin3e257_measured lin3e9_unit lin3e323_land lin3e594_prefix lin3e664_solid
 lin3e669_align lin3e525_tick lin3e34_tr lin3e672_lean lin3e259_index lin3e573_order lin3e288_reserve lin3v12_slot.
Local Opaque lin3h15_e504_hist.due AP.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
(* The contact visit of an occupied root, route free (b = the origin flag, true: the line).
   short_scanL : C odd, price x of marker (C+1)/2 at most AP: the scan every such visit starts from;
   mid_walk    : the ordinary merge visit when the digits of x say so (lin3xb1_scan.mergePriceL);
   edge_band   : they do on the line whenever 15 A <= 352 X. *)
Import lin3x08_tick.
Local Notation firstOverL := lin3h68_root.firstOverL.
Definition capL (b:lin3h15_base.Line) k C := C mod 2=1 /\ (valueAt (lowD k 3) (dueL b k 0) C (markerAt 2 C)<=AP (upperP k))%Z.
Theorem short_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> capL b k C ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F [Odd Cp]. destruct (lin3h70_root.bottom_readyL b k (ltac:(clear - K;lia))) as [V _].
 refine (lin3e669_scan.scan_core _ _ C V (proj2 (proj2 (proj2 (proj2 (bottom_ledger k 3 ltac:(lia)))))) Odd _ Cp).
 intros i I N. exact (bottom_landL b k C C i K F (le_n _) I N).
Qed.
Theorem mid_walk b k C G a z R :
 let P:=upperP k in let m:=markerAt 2 C in
 let v:=(m,sixGap P,Some (hold P G a),@None N) in
 7<=k -> firstOverL b k C -> lin3xb1_scan.mergePriceL b k C -> rich P G -> (0<=a)%Z -> (4100<=hold P G a)%N ->
 walks P (dueL b k C) (@lin3h15_e505_step.line b k C v z) R (@lin3h15_e505_step.line b k (S C) (@lin3h15_e505_step.advance b k C v) z) R /\
 intact (lowD k 3) (dueL b k 0) (S C) m.
Proof.
 intros P m v K F Price Rich Pos Hg.
 set (d:=lowD k 3). set (r:=dueL b k 0).
 destruct (lin3xb1_scan.mid_scanL b k C K F Price) as (Scan & LP & RL & New). fold d r m in Scan,LP,RL,New.
 change (dP d) with P in Scan,LP,RL.
 split;[|exact New].
 destruct (lin3h70_root.bottom_readyL b k (ltac:(clear - K;lia))) as [V _]. fold d r in V.
 assert (MC:m<=C) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);pose proof (proj1 Price) as O;
   pose proof (Nat.div_mod C 2 ltac:(lia));lia).
 pose proof (floor_value d r C m V MC) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 change (dP d) with P in Reg,HOG,HKU.
 pose proof (proj2 (proj2 Price)) as XA. change (upperP k) with P in XA. fold d r m in XA.
 pose proof (large_any P (valueAt d r C m) G a (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (C0:0<C) by (pose proof (Nat.div_mod C 2 ltac:(lia));pose proof (proj1 Price);lia).
 assert (W1:@lin3h15_e504_class.writes b k C m=saved d r C m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (W2:@lin3h15_e504_class.writes b k (S C) m=saved d r (S C) m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (CX:rowIn d r C=dueL b k C) by (apply lin3h70_root.bottom_cashL;lia).
 assert (XE:lin3e257_gate.outR d (dueL b k C) m=valueAt d r C m) by (rewrite <-CX;reflexivity).
 unfold lin3h15_e505_step.line,lin3h15_e505_step.advance,localNext,v,lin3h15_e505_step.frame. cbv zeta.
 fold d. change (dP d) with P. rewrite XE,W1,W2,<-CX,<-RL,<-LP.
 refine (lin3ya6_mid.mid_merge d (rowIn d r C) (saved d r C m) (hold P G a) z R Scan Hg _ _);change (dP d) with P;rewrite LP.
 - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   assert (0<=valueAt d r C m)%Z by lia. nia.
 - exact Room.
Qed.
Theorem edge_band k C : 7<=k -> firstOverL true k C -> C mod 2=1 -> (15*lin3e772_index.chargeAt (upperP k) (@lin3yb1_mnum.lx true k C)<=352*4^Z.of_nat (upperP k))%Z ->
 lin3xb1_scan.mergePriceL true k C.
Proof.
 intros K F Odd Hi. assert (C1:1<=C) by (pose proof (Nat.div_mod_eq C 2);lia). destruct (lin3yb1_mnum.lx_nums k C K F C1) as (_ & _ & _ & _ & X0).
 split;[exact Odd|]. exact (lin3x05_three.edge_at k (@lin3yb1_mnum.lx true k C) ltac:(lia) (lin3yb1_mnum.lx_res k C K F C1) X0 Hi).
Qed.
End lin3xy3_scan.
