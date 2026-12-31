(* 8 former files, each a module of its old name. *)
From L3 Require Import b2_to_s3_walk e270_land_to_land d0_to_e18_cycle e112_to_e216_room e197_to_e356_size e206_to_e618_low e221_to_e308_gate
 e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e445_to_i49_final e494_to_h10_route e495_to_e498_short
 e53_to_e231_rear e595_to_e595_mass e724_to_xv5_poly e9_to_e16_pi ex6_to_ex6_wave h42_to_xg2_three e136_to_e608_balance e210_to_e690_price.
From L3 Require lin3b1_jump lin3e221_loop lin3e233_train lin3e27_geo lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.


Module lin3e588_cost.
Import lin3e566_stream.
(* The prices of the table of a level. Each entry sends the next its
   first call, beginning with the price before the opening of the root. *)
Notation tier := lin3e41_tow.mkLd.
Fixpoint stackValue o k i :=
 match i with
 | 0=>lin3e636_base.before o k
 | S j=>rowSend (tier k j) (stackValue o k j) 0
 end.
End lin3e588_cost.

Module lin3e648_mark.
Import lin3e27_geo lin3e41_tow lin3e570_row lin3e573_order lin3e588_cost lin3e644_floor lin3ex6_wave.
Local Opaque rowFund rowPrice.
Import lin3x17_row lin3e641_seed.
Local Open Scope Z_scope.
Local Notation U k i := (bound_age (k-3-i)).
(* What every entry of the table brings: its least value, the congruence of its amount, and an amount that is
   enough for all the visits before the tenth one at the top. *)
Definition funded k i r := let W:=capital (tier k i) r in dlo (tier k i)<=r /\ carried k i W /\ covers k i W (U k i).
Lemma prefix k i r : (3<=k)%nat -> (i+3<=k)%nat -> funded k i r -> rowPrefix (tier k i) (capital (tier k i) r) r (U k i).
Proof.
 intros K I (Low & Carried & Cov). pose proof (proj1 (tower_descriptor k i ltac:(lia) ltac:(lia))) as D.
 apply (carried_prefix k i r _ ltac:(lia) ltac:(lia) (Z.lt_le_incl _ _ (proj1 Cov)) Carried). split;[exact Low|].
 apply (proj2 (lin3e586_gain.price_strict _ (dkap (tier k i)) _ _ (proj1 (proj2 D)))).
 change (capital (tier k i) (valueAt (tier k i) r (U k i) (U k i/2))<vL (dlam (tier k i)) (dkap (tier k i)) (dM (tier k i)+1)).
 rewrite mass_mark by (assumption || (apply Nat.Div0.div_le_upper_bound;lia)).
 exact (lin3e641_rate.covered_price k i _ _ _ K Cov (le_n _)).
Qed.
(* The first two blocks of a paid prefix determine the entire next
   clock. Both origins can always pay for the first call. *)
Theorem all_funded b k i : (3<=k)%nat -> (i+3<=k)%nat -> funded k i (stackValue b k i).
Proof.
 intros K I. induction i as [|i IH].
 - split;[exact (proj1 (lin3root_row.band b k ltac:(lia)))|]. split;[exact (carried_first b k K)|].
   destruct (covers_root k K) as [_ H]. split;[exact (lin3h68_root.start_positive b k K)|].
   rewrite (lin3h68_root.mass_scale b k K) in H. pose proof (lin3h68_root.start_positive b k K) as S0. pose proof (lin3e699_guard.factor_range b) as F.
   rewrite Nat.sub_0_r. refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;pose proof (lin3e669_origin.turn_rate 0);lia]|].
   change (lin3h17_e546_gate.startMass b k<=lin3e699_guard.seedFactor b*lin3h17_e546_gate.startMass b k). clear - S0 F. nia.
 - specialize (IH ltac:(lia)). pose proof IH as (_ & Carried & Cov). pose proof (age_floor (k-3-S i)) as A.
   assert (Age:U k i=(4*U k (S i)+12)%nat) by (replace (k-3-i)%nat with (S (k-3-S i)) by lia;reflexivity).
   assert (Origin:capital (tier k (S i)) (stackValue b k (S i))=lin3e566_weight.childWeight (dP (tier k i)) (dlam (tier k i)) (capital (tier k i) (stackValue b k i)))
    by exact (lin3h42_mass.clock_mass _ _ _ _ (prefix k i _ K ltac:(lia) IH) ltac:(lia)).
   rewrite Age in Cov. unfold funded.
   split;[exact (level_floor k i 3 _ _ ltac:(lia) (proj1 Cov) ltac:(lia) Origin)|]. rewrite Origin.
   split;[exact (carried_up k i _ K Carried)|exact (lin3e641_rate.child_covers k i _ _ ltac:(lia) K Cov)].
Qed.
Corollary inward b k i : (3<=k)%nat -> (i+3<=k)%nat ->
 rowPrefix (tier k i) (capital (tier k i) (stackValue b k i)) (stackValue b k i) (U k i).
Proof. intros K I. exact (prefix k i _ K I (all_funded b k i K I)). Qed.
End lin3e648_mark.

Module lin3e648_root.
(* The price test of the root is the price test of its row. *)
Import lin3e41_tow lin3e255_tick lin3e636_base lin3e570_row lin3e573_order lin3h17_e546_gate lin3e648_mark.
Section R.
Variables (o:bool) (k:nat).
Hypothesis K : 4<=k.
Local Notation d := (root k).
Local Notation r := (before o k).
Lemma mass q : (capital d (rowPrice d r q)=increase q*startMass o k)%Z.
Proof.
 rewrite (lin3root_row.opening_mass o k). destruct (inward o k 0 ltac:(lia) ltac:(lia)) as (D & _).
 exact (mass_mark d r q (q/2) D ltac:(apply Nat.Div0.div_le_upper_bound;lia)).
Qed.
Lemma limit q : rootLimit o k q <-> (rowPrice d r q<=dM d)%Z.
Proof.
 unfold rootLimit. rewrite <-mass. symmetry. exact (lin3e586_gain.price_order lin3e27_geo.lam2 _ _ _ ltac:(unfold lin3e27_geo.lam2;lia)).
Qed.
(* At the first date over the limit the row exceeds its ceiling. *)
Lemma over : (dM d<rowPrice d r (lin3e671_law.rootDateO o k))%Z.
Proof. apply Z.nle_gt. intro A. exact (proj1 (lin3h68_root.root_date o k K) (proj2 (limit _) A)). Qed.
End R.
Import lin3e525_tick.
Local Open Scope nat_scope.
Import lin3e636_base.
End lin3e648_root.


Module lin3f59_rows.
(* Plain digits depend on the shape of a row and its opening value.
   The scale and the stopping rule enter only when the row is read. *)
Import lin3e20_zone lin3e38_lvl lin3e725_tag lin3e735_plain.
Lemma plain_prefix k j W r U : 3<=k ->
 lin3x17_row.rowPrefix (lin3e41_tow.mkLd k j) W r U -> plainRow (lin3e41_tow.mkLd k j) r.
Proof.
 intros K Paid. split;[exact (lin3i37_row.rect_viable _ _ _ _ Paid)|].
 split;[|exact (tier_residue k j ltac:(lia))].
 change (PL k (S j) mod 4=0).
 apply Nat.mod_divide;[lia|]. exists (PL k j+2). change (PL k (S j)) with (Pnx (PL k j)). unfold Pnx. lia.
Qed.
End lin3f59_rows.

Module lin3zh2_arm.
Import lin3b2_rle lin3e529_install lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e572_start lin3e614_save lin3e636_ports lin3e636_base
 lin3e626_kind lin3e626_direct lin3e725_tag lin3x17_row lin3i13_top.
Local Open Scope nat_scope.
(* The far side answers a register of size q. First holds of the size p of the
   suffix that its first answer leaves. The second one adds q. *)
Lemma leaf_answers Stop (Tail Band:nat->Prop) R :
 (forall l src,Stop l (den R 0inf) src -> leaves Tail Band l src) -> answers (Deal Stop Band (tailAt Tail)) R.
Proof.
 intros Leaf l c Hold. destruct (Leaf l c Hold) as (s & p & v & dst & Fits & Good & Run & Exit).
 destruct (store_suffix Tail s p Fits) as (T & Same & Left). rewrite Same in Exit.
 exists T,v,dst. exact (conj (conj Good Left) (conj (progress_evstep _ _ _ Run) Exit)).
Qed.
Definition lastTail (First:nat->Prop) q w := exists p,First p /\ p+q+1<=w<=p+q+1+2.
Lemma last_answers (First:nat->Prop) q R : (forall p,First p -> lin3e292_room.separation q p) -> tailAt First R ->
 answers (Deal (turnStop q) (fun v=>exists p,First p /\ about (p+q+1) v) (tailAt (lastTail First q))) R.
Proof.
 intros Guard (s & p & Rear & Fits). apply leaf_answers. intros l src (I & B & Mid & Mass & Hold). rewrite <-Rear in Hold.
 destruct (direct_leaf s p _ _ _ _ _ (Guard p Fits) Mid Mass Hold) as (s' & w & v & dst & Join & Good & Go).
 exists s',w,v,dst. split;[exists p;exact (conj Fits Join)|]. split;[exists p;exact (conj Fits Good)|exact Go].
Qed.
(* Two visits prepare the contact. The third pays and seven visits
   complete the ordinary frame. *)
Theorem ten_base d W r U u (First:nat->Prop) R (B:visitState) c :
 let P:=dP d in let q:=S (Pnx P) in
 rowPrefix d W r U -> 9<=U -> plainRow d r -> largeEntry P u ->
 (forall p,First p -> lin3e292_room.separation q p) -> tailAt First R ->
 flatVisits P (rowIn d r) 10 B -> (forall Q D,answers D Q -> forall z,issue P (rowIn d r) D (B Q) B 2 z) ->
 B R 0 (singleton P u) c ->
 exists T dst w,tailAt (lastTail First q) T /\ c -[tm]->+ dst /\ B T 10 w dst /\ holdAt P w.
Proof.
 intros P q Paid H Plain Entry Guard Tail Flat Pay Init.
 destruct (ten_plan d W r U u Paid H Plain Entry) as (next & Plan & Exit & Finish).
 destruct (run_climb Flat Plan Init ltac:(lia)) as (b & Steps & Pair).
 destruct (Pay R _ (last_answers First q R Guard Tail) _ _ b Exit Pair) as (T & v & mid & ((p & Fits & Value) & Left) & Run & Done).
 destruct (Guard p Fits) as (L & High & _).
 destruct (Finish p v L High Value) as (w & Seven & Held).
 destruct (run_climb Flat Seven Done (le_n _)) as (dst & Move & End).
 exists T,dst,w. split;[exact Left|]. split;[|exact (conj End Held)].
 exact (evstep_progress_trans _ _ _ _ Steps (progress_evstep_trans _ _ _ _ Run Move)).
Qed.

End lin3zh2_arm.

Module lin3e623_top.
Import lin3e583_nine lin3b2_rle lin3e529_install lin3r_rules lin3e20_zone lin3e41_tow lin3e42_fast lin3e221_loop lin3e223_place lin3e521_scale
 lin3e565_seed lin3e570_row lin3e583_block lin3e583_four lin3e583_nine lin3e636_ports lin3e636_base lin3e641_seed lin3h05_origin lin3h53_stack
 lin3i13_top lin3i25_sizes lin3x17_row lin3ex6u_c_h50_bridge lin3zh2_arm lin3e588_cost lin3e233_mark lin3e366_train.

(* The table of a level has the root as its entry 0. The opening ends, and the return begins, when
   the contact row, the entry n+1, has made ten visits. Each entry below is then at the date that
   its successor's visits require. *)
Definition stackAt o n : visitState :=
 layersAt (lin3e41_tow.mkLd (level n)) (stackValue o (level n)) 0 (S n) (freeAtO o (S n)).

(* The machine src has just made the tenth visit of the contact row. The level
   has n rows above the root and is level n+4; every row stands at the date
   that belongs to this visit, and Tail holds of the size of the suffix
   behind the contact row. *)
Definition tenth o n (Tail:nat->Prop) src :=
 exists R w,stackAt o n R 10 w src /\ holdAt (lin3e38_lvl.PL (level n) (2+n)) w /\ lin3e626_kind.tailAt Tail R.
(* All that the rows learn about the far side: a register of size q that
   crosses it with a gap between 4^(h+3) and top leaves the common result
   for the size s (lin3e626_kind.crosses). *)
Definition farPays (Rear:bool->nat->nat->side) q h top s := forall g I B l src,
 (lin3e203_ret.power h<=Z.of_nat g<=Z.of_nat top)%Z -> lin3e233_middle.middle q I -> (Z.of_nat B<=8*lin3e93_sweep.p4 q)%Z ->
 lin3e213_contact.holding (lin3e233_word.firstOdd q I) B l (Rear true h g) src -> lin3e626_kind.crosses s l src.

(* The opening height e and the level fix every height up to
   the contact: t at the last register of row i, h after its turn. *)
Lemma row_sizes k e i : let C:=Pnx (upperP k) in 20<=e -> e+i+8<=C /\ C+8<=2*e ->
 let P:=lin3e38_lvl.PL k (2+i) in let t:=farE k e i in let h:=sizeD (S P) (t-2) in
 scales3 (S P) (t-2) /\ spacing P h /\ P+6<=h /\ dbHeight P h=farE k e (S i) /\ h<=farE k e (S i).
Proof.
 intros C E B P t h. destruct (farE_balance k e i ltac:(lia)) as (_ & T & _ & N).
 pose proof (row_floor k i) as LP. fold C in T,LP. fold P in T,N,LP. clearbody C P. unfold h.
 unfold spacing,scales3,dbHeight,lin3e371_end.endHeight,sizeD,lin3e233_train.z3,PEof in *;repeat split;lia.
Qed.

Section Rows.
Variables (o:bool) (n:nat).
Local Notation k := (level n).
Local Notation C := (Pnx (upperP k)).
Local Notation D := (lin3e41_tow.mkLd k).
Local Notation R := (stackValue o k).
Local Notation P i := (dP (D i)).
Local Notation f i := (rowIn (D i) (R i)).
Lemma Level : k=n+4.
Proof. unfold level. lia. Qed.
Lemma next_width i : P (S i)=Pnx (P i).
Proof. reflexivity. Qed.
Lemma next_age l : S (bound_age (S l))=thirdDate (S (bound_age l)).
Proof. unfold thirdDate. cbn [bound_age]. lia. Qed.
Lemma row_paid i : i<=S n -> rowPrefix (D i) (lin3e573_order.capital (D i) (R i)) (R i) (bound_age (S n-i)).
Proof.
 intro I. pose proof Level. replace (S n-i) with (k-3-i) by lia. exact (lin3e648_mark.inward o k i ltac:(lia) ltac:(lia)).
Qed.
(* A parent makes nine visits before its first child visit, and
   four more for each visit of that child. The last paid index
   is therefore eight plus four times the child's visit count. *)
Lemma budgets i l : i+l=n -> RegA (P i) /\ forall j,j<=S (bound_age l) -> routePaid (D i) (R i) j.
Proof.
 intro I. pose proof Level. pose proof (row_paid i ltac:(lia)) as Paid. split;[exact (proj1 (proj2 Paid))|].
 intros j B. apply (rect_paid _ _ _ _ Paid).
 replace (S n-i) with (S l) by lia. cbn [bound_age]. lia.
Qed.
Variable e:nat.
Local Notation E := (farE k e n).
Hypothesis Size : 20<=e /\ e+n+8<=C /\ C+10<=2*e.
Lemma heights i : i<=n -> farE k e i<=E.
Proof.
 intro I. pose proof Level. replace (farE k e n) with (farE k e (n-i+i)) by (f_equal;lia). generalize (n-i). intro a.
 induction a as [|a IH];[apply le_n|]. cbn [Nat.add].
 pose proof (proj2 (proj2 (proj2 (farE_balance k e (a+i) ltac:(lia))))). lia.
Qed.
(* The size s of the far side and of the register that crosses it. Its two
   bounds are all that the descent asks of the far side. *)
Variable s:nat.
Local Notation W := (lin3e38_lvl.PL k (2+n)).
Hypothesis Wide : 2*W+7<=s /\ s+7<=Pnx W.
Local Notation FirstTail := (fun p=>s<=p<=s+2).
Local Notation q := (S (Pnx (P (S n)))).
Lemma guard p : FirstTail p -> lin3e292_room.separation q p.
Proof.
 intro L. pose proof Level. pose proof (row_floor k n : C<=W) as Floor.
 assert (Low:28<=W) by lia. clear - L Low Wide. unfold lin3e292_room.separation. change (P (S n)) with W. set (w:=W) in *. clearbody w. unfold Pnx in *. lia.
Qed.

(* Row i in its first eight visits. A fresh register of the height of the row
   makes three visits. At the fourth its successor falls over the end of the
   row and asks what stands behind. The amount v that comes back pays for four
   more, and they put a seed in the next row. *)
Lemma eight_visits i l B T y (Pays:nat->Prop) Leaves c : i+l=n ->
 serves (P i) (f i) (S (bound_age (S l))) B -> lin3h13_start.pricedAt (farE k e i) y -> B T 1 (lin3e520_gaps.fresh (y+2)) c ->
 answers (Deal (turnStop (S (P (S i)))) Pays Leaves) T -> (forall v,Pays v -> (64*lin3e93_sweep.p4 (S (P (S i)))<=Z.of_nat (v+2))%Z) ->
 exists T' v u dst,Pays v /\ Leaves T' /\ seeds (P (S i)) v u /\ c -[tm]->+ dst /\ overV B (D i) (R i) T' 0 (lin3e572_start.singleton (P (S i)) u) dst.
Proof.
 intros I [Flat Pay] Amount Start Ans Large. destruct (budgets i l I) as (Reg & Fund). pose proof Level as Lv.
 pose proof (row_paid i ltac:(lia)) as Paid.
 destruct (farE_balance k e i ltac:(lia)) as (_ & Height & _). pose proof (row_floor k i) as Floor.
 change (lin3e38_lvl.PL k (2+i)) with (Pnx (P i)) in Height,Floor. set (h:=farE k e i) in *.
 (* the amount fixes the height only up to two *)
 assert (Exact:exists t,2*P i+7<=t<=h /\ (lin3e93_sweep.p4 t<=Z.of_nat (y+2)<=80*lin3e93_sweep.p4 t)%Z).
 { assert (Low:2*P i+9<=h) by (clear - Height Floor Size;unfold Pnx in *;lia). unfold lin3h13_start.pricedAt in Amount.
   destruct (Z.le_gt_cases (lin3e93_sweep.p4 h) (Z.of_nat (y+2)));[exists h;lia|exists (h-2)].
   pose proof (lin3e93_sweep.p4plus 2 (h-2)) as E2. replace (2+(h-2)) with h in E2 by lia. change (lin3e93_sweep.p4 2) with 16%Z in E2. lia. }
 destruct Exact as (t & Low & Band).
 destruct (first_exit _ _ t (y+2) Reg (rect_bill _ _ _ _ Paid ltac:(pose proof (age_floor (S n-i));lia)) (proj1 Low) ltac:(lia) Band) as [Three Short].
 destruct (run_climb Flat Three Start ltac:(cbn [bound_age];lia)) as (c1 & Move & Ready).
 destruct (Pay T _ Ans 4 _ ltac:(cbn [bound_age];lia) _ c1 (lin3e582_cap.short_exit _ _ _ Reg Short) Ready) as (T' & v & c2 & (Value & Tail) & Run & Back).
 destruct (birth _ _ (fourthRow (D i) (R i) (y+2)) v Reg (proj1 (rect_hit _ _ _ _ Paid 5 ltac:(pose proof (age_floor (S n-i));lia))) eq_refl Short (Large v Value)) as (z & u & Seed & Plan & Over).
 destruct (run_climb Flat Plan Back ltac:(cbn [bound_age];lia)) as (dst & Lift & Free).
 exists T',v,u,dst. split;[exact Value|]. split;[exact Tail|]. split;[exact Seed|]. split;[|exact (ex_intro _ z (conj Over Free))].
 exact (evstep_progress_trans _ _ _ _ Move (progress_evstep_trans _ _ _ _ Run Lift)).
Qed.

(* What the words behind the rows can do: they answer both contacts up to the
   height E, and there the far side answers the first crossing. *)
Variable Kept:bool->nat->list run->Prop.
Hypotheses (Turns:lin3h13_start.turns Kept E)
 (Far:forall T,Kept true E T -> answers (Deal (turnStop (S W)) (lin3e626_kind.about s) (lin3e626_kind.tailAt FirstTail)) T).
(* From a fresh register in row i to the tenth visit of the contact row, row
   n+1. In the last row above the root (i=n) the far side answers, and the seed
   is a large one in the contact row. Otherwise the answer puts a narrow seed
   in row i+1, whose first contact leaves a fresh register there. *)
Theorem descend l i B T y c : i+l=n ->
 serves (P i) (f i) (S (bound_age (S l))) B -> Kept true (farE k e i) T ->
 lin3h13_start.pricedAt (farE k e i) y -> B T 1 (lin3e520_gaps.fresh (y+2)) c ->
 exists T' dst w,lin3e626_kind.tailAt (lastTail FirstTail q) T' /\ c -[tm]->+ dst /\
   layersAt D R i (S l) B T' 10 w dst /\ holdAt (P (S n)) w.
Proof.
 pose proof Level as Lv. revert i B T y c. induction l as [|l IH];intros i B T y c I All Held Amount Start;
   destruct (budgets i _ I) as (Reg & Fund).
 - replace i with n in * by lia. pose proof (row_floor k n : C<=W) as Floor.
   assert (Large:forall v,lin3e626_kind.about s v -> (64*lin3e93_sweep.p4 (S W)<=Z.of_nat (v+2))%Z /\ forall u,seeds W v u -> lin3e614_save.largeEntry W u).
   { intros v (V1 & V2).
     pose proof (lin3e216_room.compare_p4 (7+(W+W)) s ltac:(lia)) as L1. pose proof (lin3e216_room.compare_p4 _ _ (proj2 Wide)) as L2.
     pose proof (lin3e216_room.compare_p4 (S W) (W+W) ltac:(lia)) as L3.
     rewrite lin3e93_sweep.p4plus in L1,L2. change (lin3e93_sweep.p4 7) with 16384%Z in L1,L2.
     pose proof (lin3e93_sweep.four_pos (S W)) as L4. clear - V1 V2 L1 L2 L3 L4. split;[lia|]. intros u (_ & U). unfold lin3e614_save.largeEntry. lia. }
   destruct (eight_visits n 0 B T y _ _ c ltac:(lia) All Amount Start (Far T Held) (fun v A=>proj1 (Large v A))) as (T1 & v & u & c1 & Value & Tail & Seed & Run & Next).
   destruct (parent_service _ _ 10 Reg Fund _ All) as [ChildFlat ChildPay].
   rewrite <-next_width in ChildFlat,ChildPay.
   pose proof (row_paid (S n) (le_n _)) as Paid. rewrite Nat.sub_diag in Paid.
   destruct (ten_base (D (S n)) _ (R (S n)) 9 _ FirstTail T1 _ c1 Paid (le_n _)
     (lin3f59_rows.plain_prefix k (S n) _ _ _ ltac:(lia) Paid) (proj2 (Large v Value) u Seed) guard Tail ChildFlat (fun Q D A z=>ChildPay Q D A 2 z ltac:(lia)) Next)
     as (T2 & dst & w & Suffix & Finish & End).
   exists T2,dst,w. split;[exact Suffix|]. split;[exact (progress_trans _ _ _ _ Run Finish)|exact End].
 - destruct (row_sizes k e i (proj1 Size) ltac:(lia)) as (Fit & Space & Near & Height & Cap).
   change (lin3e38_lvl.PL k (2+i)) with (P (S i)) in *. pose proof (heights (S i) ltac:(lia)) as Low. set (h:=sizeD _ _) in *.
   assert (Narrow:forall v,lin3h13_start.pricedAt h v -> (64*lin3e93_sweep.p4 (S (P (S i)))<=Z.of_nat (v+2))%Z /\ forall u,seeds (P (S i)) v u -> lin3e306_gap.short_gap (P (S i)) u).
   { intros v Band. destruct Space as (_ & Top & _). unfold lin3h13_start.pricedAt in Band.
     pose proof (lin3e216_room.compare_p4 (3+S (P (S i))) (h-2) ltac:(lia)) as L1. pose proof (lin3e216_room.compare_p4 _ _ Top) as L2.
     rewrite lin3e93_sweep.p4plus in L1,L2. change (lin3e93_sweep.p4 3) with 64%Z in L1. change (lin3e93_sweep.p4 5) with 1024%Z in L2.
     clear - Band L1 L2. split;[lia|]. intros u ((U1 & U2) & _). split;[exact U1|lia]. }
   destruct (eight_visits i (S l) B T y _ _ c I All Amount Start (proj1 Turns _ _ T Fit (Nat.le_trans _ _ _ Cap Low) Held) (fun v A=>proj1 (Narrow v A)))
     as (T1 & v & u & c1 & Value & Held1 & Seed & Run & Next).
   rewrite next_age in All. pose proof (parent_service _ _ (S (bound_age (S l))) Reg Fund _ All) as NextRow. rewrite <-next_width in NextRow.
   destruct (budgets (S i) l ltac:(lia)) as (Reg1 & _).
   destruct (proj2 NextRow T1 _ (proj2 Turns _ _ T1 Space ltac:(rewrite Height;exact Low) Held1) 0 _ ltac:(lia) _ c1
     (lin3e537_drive.loose_exit _ _ _ Reg1 (rect_lone _ _ _ _ (row_paid (S i) ltac:(lia))) (proj2 (Narrow v Value) u Seed)) Next)
     as (T2 & y2 & c2 & (Band & Held2) & Hit & Back).
   cbn [price] in Band. rewrite Height in Band,Held2.
   destruct (IH (S i) _ T2 y2 c2 ltac:(lia) NextRow Held2 Band Back) as (T3 & dst & w & Suffix & Finish & End).
   exists T3,dst,w. split;[exact Suffix|]. split;[|exact End].
   exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Hit Finish)).
Qed.
End Rows.

(* From a register at the root to the tenth visit of the contact row, for
   either origin and any word behind the register. The root enters as an
   ordinary row. *)
Theorem ten_visits (o:bool) n e s i top Rear (Tail:nat->Prop) src :
 let k:=level n in let C:=Pnx (upperP k) in let W:=lin3e38_lvl.PL k (2+n) in let E:=farE k e n in
 20<=e /\ e+n+8<=C /\ C+10<=2*e -> 2*W+7<=s /\ s+7<=Pnx W ->
 E+3<=i -> lin3h13_start.contacts Rear -> farPays Rear (S W) E top s ->
 (forall x,s+Pnx W+2<=x<=s+Pnx W+6 -> Tail x) ->
 (exists c,src -[tm]->+ c /\ lin3h13_start.registerAt o n e i top Rear c) ->
 exists dst,src -[tm]->+ dst /\ tenth o n Tail dst.
Proof.
 intros k C W E Size Wide Cap Con Far Fits (c & To & v & T & Amount & Held & Start).
 assert (Lv:k=n+4) by (unfold k,level;lia). assert (K:4<=k) by lia. pose proof (age_floor (S n)) as Nine.
 assert (Room:roomAtO o (S n) (S (bound_age (S n))-1)).
 { apply lin3e548_count.room_bound. pose proof (budget_size k K) as B.
   pose proof (age_floor (k-4)). replace (k-4) with n in * by (unfold k;lia). change (S (S n)+2) with k. cbn [bound_age] in *. lia. }
 pose proof (lin3root_row.root_serves o (S n) _ Room) as All.
 destruct (descend o n e Size s Wide (lin3e602_drive.kept i top Rear) (lin3h13_start.rear_turns Rear i top E Con Cap)
   ltac:(intros T0 (g0 & Top0 & Money0 & Store0);apply leaf_answers;intros l src0 (I & B & Mid & Mass & Hold);rewrite <-Store0 in Hold;
     exact (Far g0 I B l src0 (conj (lin3e599_cross.cross_budget _ _ _ Cap Money0) (inj_le _ _ Top0)) Mid Mass Hold))
   n 0 _ T v c eq_refl All Held Amount Start)
   as (T1 & dst & w & (s1 & x & Suffix & p & Near & Join) & Finish & End & Stay).
 exists dst. split;[exact (progress_trans _ _ _ _ To Finish)|].
 exists T1,w. split;[exact End|]. split;[exact Stay|].
 exists s1,x. split;[exact Suffix|]. apply Fits. change (lin3e41_tow.dP (lin3e41_tow.mkLd (level n) (S n))) with W in Join. lia.
Qed.
End lin3e623_top.

Module lin3f54_fee.
Import lin3e9_unit lin3e20_zone lin3e227_upper lin3e525_tick lin3b1_jump lin3e93_sweep lin3e38_sz lin3e297_threshold.
Local Opaque p4.
Lemma cost_band P : RegSz P -> (0<=KR P+tollL P<=64*p4 P /\ (KR P+tollL P) mod 4=0)%Z.
Proof.
 intro R. pose proof (costs_positive P R) as [A B].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U. pose proof (L_A P R) as L.
 rewrite p4_eq. split;[lia|]. rewrite K,U.
 replace (24*Z.of_N (LpN P)-9*Z.of_nat P-4+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z
  with (4*(8*Z.of_N (LpN P)-3*Z.of_nat P-2))%Z by ring.
 rewrite Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma next_scale P : (4096*p4 P<=p4 (Pnx P))%Z.
Proof.
 pose proof (lin3e216_room.compare_p4 (P+6) (Pnx P) ltac:(unfold Pnx;lia)) as H.
 rewrite !p4_eq in *. rewrite Nat2Z.inj_add,Z.pow_add_r in H by lia.
 change (4^Z.of_nat 6)%Z with 4096%Z in H. lia.
Qed.
End lin3f54_fee.

Module lin3h78_wide.
Import lin3e9_unit lin3b1_jump lin3e227_upper lin3e38_sz.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma toll_form n : RegSz n -> 3*tollL n=32*4^Z.of_nat n-9*Z.of_nat n-20.
Proof.
 intro R. pose proof (lin3e38_sz.UK_R n R) as U. pose proof (lin3e38_sz.L_A n R) as A.
 revert U A. generalize (tollL n) (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma ap_form n : RegSz n -> AP n=8*4^Z.of_nat n-3*Z.of_nat n-12.
Proof.
 intro R. rewrite (lin3e38_sz.AP_R n R). pose proof (lin3e38_sz.L_A n R) as A.
 revert A. generalize (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
End lin3h78_wide.
