(* 7 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e111_conv_to_int e131_to_f79_base e134_to_i06_rear e17_to_e54_endl e22_to_e57_ev
 e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e478_to_e478_gen e83_to_e105_model e89_to_e493_accept e89_to_e701_range
 f10_to_f10_stage e126_to_e402_gate e556_to_i44_tape.
From L3 Require Import e108_to_xv8_fall e137_to_e293_walk e21_to_e196_balance e227_to_e373_lift e9_to_e16_pi.
From L3 Require lin3r_rules lin3e35_kap lin3e108_l1s lin3e94_trunc lin3e134_tok lin3e478_seed lin3e705_end lin3h94_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f11_walk.
Import lin3e37_lean lin3e108_l1s lin3e708_shape.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The pairs of a turn leave their words in reverse order. Every word after the
   first has the same incoming gap and leaves the first word untouched. *)
Inductive seriesL k n : nat -> nat -> list obL -> Prop :=
| baseL : 1<=n -> seriesL k n n 1 []
| extendL t u tail m o : seriesL k n t u tail -> 1<=m -> m+3<=t -> emitted k (L6K k) t m o -> seriesL k n (m+1) (S u) (o::tail).
Definition seriesW k G n t u os : Prop :=
 exists m o pre, os=pre++[o] /\ 1<=m /\ m+1<=n /\ emitted k G n m o /\ seriesL k (m+1) t u pre.
End lin3f11_walk.

Module lin3e709_render.
Import lin3e108_l1s lin3e708_shape lin3e331_unit lin3e51_sweepv lin3e709_body lin3e709_stage lin3b2_rle lin3e20_zone lin3e9_inv lin3e108_l1
 lin3e17_val lin3d25_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition wordSide k o := objsV [view k o].
Lemma render_word k G n m o os R :
 emitted k G n m o ->
 den (runsL k (o::os) R) 0inf=
 wordSide k o (trailR (pending o) (den (runsL k os R) 0inf)).
Proof.
 intros D. destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - unfold wordSide,view. cbn [runsL fst snd pending core lastG objsV].
   rewrite denA_some,trailRuns_den. unfold train. rewrite <-dts_dtsN. reflexivity.
 - unfold wordSide,view. cbn [runsL pending core lastG objsV].
   unfold leanRuns. rewrite trailRuns_den,denA_some,trailRuns_den. unfold train. rewrite <-dts_dtsN.
   rewrite markers,map_app,lin3d31_child.trainR_app. reflexivity.
Qed.
End lin3e709_render.

Module lin3e709_walk.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lastSide (f:bool) u := xorb f (Nat.even u).
Lemma nextSide f u : lastSide f (S u)=lastSide (negb f) u.
Proof.
 unfold lastSide. rewrite Nat.even_succ. unfold Nat.odd.
 destruct f,(Nat.even u);reflexivity.
Qed.
End lin3e709_walk.

Module lin3f12_gap.
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3k_phi lin3e55_even.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition resM (b:bool) (xs:list N) (g:N) :=
 if b then match xs with []=>4+rN g mod 2 | _=>rN g end else rN g.
Lemma six_gap k : N.of_nat (6*Lp (PK k))=L6K k.
Proof. rewrite <-LpN_nat6,N2Nat.id. reflexivity. Qed.
End lin3f12_gap.

Module lin3x04_series.
(* A register meets a word on F1 or FE and leaves it on FE or FV. The
   markers behind the word bring FV back to F1 and keep FE. *)
Import lin3e126_read lin3f79_train lin3e714_read lin3e714_step lin3e111_marg lin3e35_kap lin3e37_lean lin3e707_token lin3e707_cost lin3e108_l1s
 lin3e707_train lin3e708_shape lin3e331_unit lin3e709_body lin3e709_stage lin3b2_rle lin3e93_sweep lin3e709_render lin3f10_guard lin3f10_stage
 lin3e105_skel lin3e709_walk lin3f11_walk lin3f27_link.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation StepM := lin3f79_base.StepOKL.
Definition facing (b:bool) := if b then FE else F1.
Definition past (b:bool) := if b then FV else FE.
Lemma close_gap r Y x b w s g :
 x<=1 -> (1<=r)%Z -> (256<=Y)%Z -> (BQ (lag (facing b) x+w)<=Z.of_N g<=64*Y)%Z ->
 frontAt x r Y (facing b) w 2 s ->
 exists d,Read s Long g d /\ frontAt x r Y (past b) (w+2) (rN g) d.
Proof.
 intros X R C U H.
 refine (end_r r Y (fK (facing b)) (headDigit (facing b) x) (lag (facing b) x+w) s g _ _ _ R C H U _).
 destruct x as [|[|x]];[destruct b|destruct b|lia];
   unfold after,headOf,sizeOf,restOf;cbn [facing past lag headDigit fK reads kind turn more flipH Nat.eqb orb Nat.sub Nat.ltb Nat.leb];do 3 f_equal;lia.
Qed.
Lemma facing_lag b x : lag (facing b) x<=1.
Proof. destruct b;cbn [facing lag];lia. Qed.
Lemma facing_kind b : fK (facing b)<>KV.
Proof. destruct b;discriminate. Qed.
Lemma word_readX r k G n m o x b w s : x<=1 -> (1<=r)%Z -> 3<=k -> w+PK k+2<=ceiling k ->
 emitted k G n m o -> frontAt x r (p4 (PK k)) (facing b) w 2 s ->
 exists d,Obj s (view k o) d /\ frontAt x r (p4 (PK k)) (past b) (w+length (core k o)+2) 1 d.
Proof.
 intros X R K C D F.
 destruct (large_scale k K) as (P & A & B). pose proof (facing_lag b x) as Lg.
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & Rs & J & _).
 destruct (core_read_r r k G n m o (fK (facing b)) (headDigit (facing b) x) (lag (facing b) x+w) s R K (facing_kind b)
   ltac:(lia) D F) as (a & E & G1).
 rewrite <-Nat.add_assoc in G1.
 pose proof (small_cost (P0K k) (lag (facing b) x+(w+length (core k o))) ltac:(lia) ltac:(unfold ceiling in C;lia)).
 destruct (close_gap r (p4 (PK k)) x b (w+length (core k o)) a (lastG o) X R ltac:(lia) ltac:(lia) G1) as (d & T & M).
 rewrite Rs in M. exists d. exact (conj (obj_long _ _ _ _ _ E T) M).
Qed.
(* The same marker calculation applies between complete words and
   before a partial final word, where the reserve has been increased. *)
Lemma read_markers r k x (b:bool) w xs g Y s :
 x<=1 -> (1<=r)%Z -> 3<=k -> w+length xs+2<=ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (p4 (P0K k)<=Z.of_N g<=64*Y)%Z ->
 frontAt x r Y (past b) w 1 s ->
 exists d,Train s (xs++[g]) d /\
 frontAt x r Y (facing (negb b)) (w+length xs+1) (lin3f12_gap.resM b xs g) d.
Proof.
 intros X R K C Bx Yp G M.
 destruct (large_scale k K) as (A & P & H).
 assert (Y0:(256<=Y)%Z) by lia.
 destruct (marks_read (past b) r x Y (p4 (P0K k)) w 1 (xs++[g]) s X R Y0) as (d & T & D);[| | |exact M|].
 - apply Forall_app. split;[revert Bx;apply Forall_impl;intros a (U & V);lia|constructor;[lia|constructor]].
 - apply small_cost;[lia|]. rewrite length_app. unfold ceiling in C. destruct b;cbn [past settled lag length];lia.
 - intros _. split;[lia|destruct xs;discriminate].
 - exists d. split;[exact T|]. rewrite length_app,Nat.add_assoc in D.
   replace (lin3f12_gap.resM b xs g) with (markRes (past b) 1 (xs++[g])) by (destruct b;[destruct xs as [|y [|z xs]]|];try reflexivity;exact (endRes_snoc _ g _)).
   destruct b;exact D.
Qed.
(* whole words only; the object that the base stands for is not in the list *)
Lemma lateL_bound k n t u os : seriesL k n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.
Lemma runsL_snoc k o os R : runsL k (os++[o]) R=runsL k os (runsL k [o] R).
Proof. induction os as [|a os IH];[reflexivity|]. cbn [app runsL] in *. destruct a;rewrite IH;reflexivity. Qed.
(* The width plus the outstanding words and date is
   constant. The longest prefix fits whenever the endpoint fits. *)
Theorem words_walk x r k n t u os : x<=1 -> (1<=r)%Z -> 3<=k -> seriesL k n t u os ->
 forall f q s,q+u*(PK k+3)+n<=ceiling k+t+PK k -> frontAt x r (p4 (PK k)) (facing f) q 2 s ->
 exists d w obj len,StepM s obj len d /\ frontAt x r (p4 (PK k)) (facing (lastSide f u)) w 2 d /\
 q<=w /\ w+PK k+3+t=q+u*(PK k+3)+n /\
 (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X R K H. induction H as [N|t u os m o H IH M N D];intros f q s C F.
 - assert (U:lastSide f 1=f) by (unfold lastSide;destruct f;reflexivity).
   exists s,q. do 2 eexists. split;[exact (train_nil s)|].
   rewrite U. split;[exact F|]. split;[lia|]. split;[lia|]. intro T. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *. destruct (lateL_bound _ _ _ _ _ H) as (Bd & U1).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (word_readX r k _ _ _ o x f q s X R K ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,app_length in I. cbn [length] in I. destruct (last_gap k K) as (G & Rs).
   destruct (read_markers r k x f (q+length (core k o)+2) xs (L6K k) _ a X R K
     ltac:(lia) B (Z.le_refl _) G A) as (d & V & T).
   assert (Z:lin3f12_gap.resM f xs (L6K k)=2)
     by (unfold lin3f12_gap.resM;destruct f;[destruct xs;[cbn [length] in I;lia|]|];exact Rs).
   rewrite Z in T. rewrite <-Y in V.
   destruct (IH (negb f) (q+length (core k o)+2+length xs+1) d ltac:(lia) T) as (e & w & obj & len & L0 & Uu & W & J & Eq).
   exists e,w. do 2 eexists.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ E (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _
   V L0))|].
   rewrite nextSide. split;[exact Uu|]. split;[lia|]. split;[lia|].
   intro Rr. rewrite (render_word _ _ _ _ _ _ _ D),Eq,markers. reflexivity.
Qed.
Theorem wide_walkX r k G n t u os x : x<=1 -> (1<=r)%Z -> 3<=k -> seriesW k G n t u os ->
 forall f q s,q+u*(PK k+3)+n<=ceiling k+t -> frontAt x r (p4 (PK k)) (facing f) q 2 s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepM s obj len d /\ frontAt x r (p4 (PK k)) (past b) w 1 d /\
  q+u*(PK k+3)<=w+1 /\ Forall (broad k) xs /\
  w+length xs+1+t=q+u*(PK k+3)+n /\
  (forall R,den (runsL k os R) 0inf=obj (lin3e9_inv.trailR (xs++[G]) (den R 0inf))).
Proof.
 intros X R K H f q s C F b.
 destruct H as (m & o & pre & -> & _ & N & D & L).
 destruct (lateL_bound _ _ _ _ _ L) as (Bd & _).
 destruct (words_walk x r k _ _ _ _ X R K L f q s ltac:(lia) F)
   as (d & w & obj & len & St & A & W & I & Eq). fold b in A.
 destruct (word_readX r k G n m o x b w d X R K ltac:(lia) D A) as (e & E & Lv).
 destruct (emission_counts _ _ _ _ _ D) as (_ & _ & Lc & J & xs & Y & B).
 rewrite Y,length_app in J. cbn [length] in J.
 exists e,(w+length (core k o)+2),xs. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ St E)|].
 split;[exact Lv|]. split;[lia|]. split;[exact B|]. split;[lia|].
 intro T. rewrite runsL_snoc,Eq,(render_word _ _ _ _ _ _ _ D),Y. reflexivity.
Qed.
End lin3x04_series.

Module lin3v21_tight.
Import List lin3e35_kap lin3e83_law lin3e707_token lin3e108_l1s lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma tight_gaps k i n (G:N) : nth n (GsT k i n G) 0%N=G /\ skipn (S n) (GsT k i n G)=[].
Proof.
 unfold GsT. split.
 - rewrite app_nth2 by (rewrite length_map,length_seq;lia).
   rewrite length_map,length_seq,Nat.sub_diag. reflexivity.
 - apply skipn_all2. rewrite length_app,length_map,length_seq. cbn [length]. lia.
Qed.
Definition seriesT k (g:N) n t u os : Prop :=
 exists p tt pre, os=pre++[OLean p (PK k-p-1) tt g []] /\ 2<=n /\
   P0K k<=p<PK k /\ broad k (tt-2)%N /\ lin3f11_walk.seriesL k n t u pre.
(* The last gap of a trail is wide, or one object has gone into its last
   word. Only the second leaves the register on FV. *)
Definition lastGap k i t g s u os (lean:bool) :=
 if lean then seriesT k (leanGap k i t g) t s u os /\ (14<tokJ k (i+2) (t+2))%Z /\ (lin3e93_sweep.p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z
 else lin3f11_walk.seriesW k g t s u os.
End lin3v21_tight.

Module lin3h94_pass.
Import lin3r_rules lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s lin3e108_end lin3e94_trunc
 lin3e708_power lin3e708_lean lin3e708_shape lin3e134_tok lin3e478_ratio lin3e478_gen lin3e478_seed lin3f11_walk lin3e9_unit lin3e451_pairs
 lin3v21_tight lin3e137_cnt lin3e368_origin lin3e705_end lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The head of the pair i dies at the count m: the price passes the cap between its tokens m+2 and m+3. *)
Definition crosses k i m := (tokJ k (i+2) (m+3)<capK k<=tokJ k (i+2) (m+2))%Z.
Lemma bracket_crosses k i x m : 3<=k -> 1<=m -> bracket (cqK k) x m -> (x+8=pK k+6-4*Z.of_nat i)%Z -> expOK i (m+2) -> crosses k i m.
Proof.
 intros K M (X0 & Lo & Hi) X E. unfold expOK in E. split.
 - apply Z.nle_gt. intro C. apply (proj1 (cross_Y k K (i+2) (m+3) ltac:(unfold expZ;lia))) in C.
   replace (m+3) with (m+1+2) in C by lia.
   apply (proj1 (token_price k i x (m+1) K X ltac:(unfold expZ;lia))) in C.
   rewrite lift_limit,lift_price in C by lia. change (256^Z.of_nat 1)%Z with 256%Z in C. change (1021^Z.of_nat 1)%Z with 1021%Z in C. lia.
 - apply (proj2 (cross_Y k K (i+2) (m+2) ltac:(unfold expZ;lia))).
   exact (proj2 (token_price k i x m K X ltac:(unfold expZ;lia)) Lo).
Qed.
(* A head that is not full lands on a marker p of the train. *)
Definition landsOn k t p := P0K k<=p<PK k /\ hK k<=p /\ broad k (Z.to_N t-2)%N /\
 (2*4^Z.of_nat (S p)+27<=t<=3*(UKg p-Z.of_N (RloN p))+14)%Z.
Lemma lean_lands k i m : 3<=k -> 1<=m -> expOK i (m+2) -> crosses k i m -> (14<tokJ k (i+2) (m+3))%Z ->
 exists p,landsOn k (tokJ k (i+2) (m+3)) p.
Proof.
 intros K M E (Low & Cap) T. unfold expOK in E.
 assert (X:(0<=expZ (i+2) (m+3))%Z) by (unfold expZ;lia).
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK;lia).
 assert (B:(2^pK k<=5*Yq k (i+2) (m+3))%Z) by (apply Z.nlt_ge;intro C;apply (cross_Y k K (i+2) (m+3) X) in C;lia).
 assert (F:(15*Yq k (i+2) (m+3)<4*2^pK k)%Z) by (apply Z.nle_gt;intro C;apply (full_Y k K (i+2) (m+3) X) in C;lia).
 destruct (lean_Y k K (i+2) (m+3) X B F) as (W1 & W2 & K1 & K2).
 set (p:=Klean k (i+2) (m+3)) in *. clearbody p. set (t:=tokJ k (i+2) (m+3)) in *.
 pose proof (p_big k K) as Hp. pose proof (pK_big k) as Hpk.
 assert (P1:1<=p) by lia. pose proof (lin3e108_l1b.UKg_lo p P1) as HU.
 assert (Hi:(t<=3*(UKg p-Z.of_N (RloN p))+14)%Z) by (unfold RloN;lia).
 destruct (lean_token k (i+2) (m+3) K Y (conj T Low)) as (Price & W).
 pose proof (lean_floor _ _ _ _ P1 Price Hi) as Floor.
 exists p. split;[split;[exact Floor|unfold PK,pK in *;lia]|]. split;[unfold hK;destruct (Nat.odd k);lia|].
 split;[unfold mark in W;rewrite Z2N.inj_sub in W by lia;exact W|exact (conj W1 Hi)].
Qed.
(* One pair: its head becomes one word in front of the trail. *)
Lemma pair_word k a n m G objs R l c : let i:=a-2 in
 3<=k -> lin3e78_old.fits k (S a) -> 1<=m -> crosses k i m -> expOK i (n+1) -> (capK k<=tokJ k i (n+1))%Z ->
 m+2<=n \/ m+1<=n /\ (tokJ k (i+2) (m+3)<=14)%Z -> TrL k a n G objs R (residual k a 2 l) c ->
 exists o dst,c -[tm]->+ dst /\ emitted k G n m o /\ TrL k (a+2) (m+1) (L6K k) (o::objs) R l dst.
Proof.
 intros i K Fit M X E C N Start. pose proof X as (Low & Cap).
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 destruct (Z.le_gt_cases (tokJ k (i+2) (m+3)) 14) as [F|T].
 - destruct (full_step k K a n m G objs R l c Fit ltac:(lia) Cap F Start) as (dst & Run & End).
   do 2 eexists. split;[exact Run|]. split;[|exact End]. fold i.
   replace (m+3) with (S (m+2)) in Y,F by lia.
   destruct (full_price k (i+2) (m+2) K ltac:(lia) Y Cap F) as (D & Rs).
   unfold objT. replace (m+3) with (S (m+2)) by lia. apply long_unit;[exact D|exact Rs| |].
   + apply markers_paid with (n:=n);try assumption;lia.
   + rewrite length_map,length_seq. lia.
 - assert (N2:m+2<=n) by lia.
   destruct (lean_lands k i m K M ltac:(unfold expOK in *;lia) X T) as (p & Pp & Hp & Bt & Lo & Hi).
   assert (V:expOK i (m+3)) by (unfold expOK in *;lia).
   destruct (lean_price k i (m+3) K V (conj T Low)) as (D & Rs).
   destruct (split_gaps k i n G m N2) as (J & Z).
   destruct (lean_step k K a n m p G objs R l c Fit ltac:(lia) Hp (proj2 Pp) Cap Lo Hi) as (dst & Run & End);[|exact Start|].
   { fold i. rewrite J. pose proof (proj1 D) as D0. rewrite lin3e93_sweep.p4_eq in D0. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K k)) ltac:(lia) ltac:(lia)) as D1. unfold lin3e708_lean.leanGap in D0. cbv zeta in D0. clear - D0 D1. lia. }
   do 2 eexists. split;[exact Run|]. split;[|exact End]. fold i. unfold leanT. cbv zeta. rewrite J,Z.
   apply short_unit;[exact Pp|exact Bt|exact D|exact Rs| |].
   + apply markers_paid with (n:=n);try assumption;lia.
   + rewrite length_map,length_seq. lia.
Qed.
Section Seed.
Variables (k b N:nat) (y:Z).
Hypotheses (K:3<=k) (B1:1<=b) (Bs:bracket (cqK k) (start_at k y) b).
Notation count := (final_count (cqK k) (start_at k y) b).
Notation at_pair v i := (start_at k y+8*Z.of_nat v=pK k+6-4*Z.of_nat i)%Z.
Lemma counts_bracket v : 1<=count v /\ bracket (cqK k) (start_at k y+8*Z.of_nat v) (count v).
Proof.
 induction v as [|v (P & J)];[rewrite Z.add_0_r;exact (conj B1 Bs)|].
 pose proof (count_step (cqK k) (start_at k y) b v) as H. cbv zeta in H. split;[lia|].
 replace (start_at k y+8*Z.of_nat (S v))%Z with (start_at k y+8*Z.of_nat v+8)%Z by lia. exact (next_bracket _ _ _ J).
Qed.
Lemma counts_cross v i : at_pair (S v) i -> expOK i (count v+2) -> crosses k i (count v).
Proof. intros A E. destruct (counts_bracket v) as (P & J). exact (bracket_crosses k i _ _ K P J ltac:(lia) E). Qed.
(* The amount at the date t bounds the count: the head dies before t. *)
Lemma count_before v i t : at_pair (S v) i -> expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> count v+1<=t.
Proof.
 intros A E P. destruct (counts_bracket v) as (_ & X & Lo & _). enough (~t<=count v) by lia. intro T.
 apply (below_price _ _ _ _ X T) in Lo.
 apply (proj2 (token_price k i (start_at k y+8*Z.of_nat v)%Z t K ltac:(lia) ltac:(unfold expZ,expOK in *;lia))) in Lo.
 rewrite (Nat.add_comm t 2),(lin3e105_model.Yq_shift k i (2+t) E) in Lo. lia.
Qed.
(* Behind the first word every head dies at least three tokens before the end of its trail. The last one dies at the seed b. *)
Theorem trail_rest R l tail v : forall a u os c,2<=a -> at_pair v (a-2) -> lin3e78_old.fits k (a+2*v-1) ->
 expOK (a-2) (count v+2) -> (capK k<=tokJ k (a-2) (count v+2))%Z -> seriesL k N (count v+1) u os ->
 TrL k a (count v+1) (L6K k) (os++tail) R (residual k a (2*v) l) c ->
 exists os' dst,c -[tm]->* dst /\ seriesL k N (b+1) (u+v) os' /\ TrL k (a+2*v) (b+1) (L6K k) (os'++tail) R l dst.
Proof.
 induction v as [|v IH];intros a u os c A At Fit E C L Start.
 - exists os,c. rewrite !Nat.add_0_r. split;[apply evstep_refl|exact (conj L Start)].
 - pose proof (count_step (cqK k) (start_at k y) b v) as D. cbv zeta in D.
   pose proof (counts_cross v (a-2) At ltac:(unfold expOK in *;lia)) as X. destruct (counts_bracket v) as (P & _).
   replace (2*S v) with (2+2*v) in Start by lia. rewrite residual_app in Start.
   replace (count (S v)+2) with (count (S v)+1+1) in E,C by lia.
   destruct (pair_word k a (count (S v)+1) (count v) (L6K k) (os++tail) R _ c K ltac:(unfold lin3e78_old.fits in *;lia) P X E C ltac:(lia) Start) as (o & mid & Run & Em & Mid).
   assert (Ei:a+2-2=a-2+2) by lia.
   destruct (IH (a+2) (S u) (o::os) mid ltac:(lia) ltac:(lia) ltac:(replace (a+2+2*v-1) with (a+2*S v-1) by lia;exact Fit)
     ltac:(unfold expOK in *;lia) ltac:(rewrite Ei;exact (proj2 X)) (extendL _ _ _ _ _ _ _ L P ltac:(lia) Em) Mid) as (os' & dst & Run2 & L2 & End).
   exists os',dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run) Run2)|].
   replace (u+S v) with (S u+v) by lia. split;[exact L2|]. replace (a+2*S v) with (a+2+2*v) by lia. exact End.
Qed.
End Seed.
Lemma tail_turns o m h : let k:=S m+2 in let i:=firstIndex o h-2 in let y:=tailOffsetO o m in let b:=tailSeedO o m in
 2<=firstIndex o h -> 2*h+4<=cntA m o ->
 exists v,turnsLeftO o m h=S v /\ (1<=b /\ bracket (cqK k) (start_at k y) b) /\ (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z /\
 firstIndex o h+2*S v=trailEnd o m /\ lin3e78_old.fits k (firstIndex o h+2*S v-1) /\
 forall l,leftFrom k (firstIndex o h) l=residual k (firstIndex o h) (2*S v) (leftFrom k (trailEnd o m) l).
Proof.
 intros k i y b I N. assert (M:m+3=k) by (unfold k;lia).
 destruct (turns_specO o m h N) as (U & Lc). set (u:=turnsLeftO o m h) in *. destruct u as [|v];[lia|].
 pose proof (align_lastO o m i (S v) ltac:(unfold i,firstIndex in *;lia)) as H. destruct (seed_casesO o m) as (B & D). rewrite M in H,D.
 assert (Lp:1<=leftCountO o m) by (unfold leftCountO;destruct (Nat.even _);lia).
 assert (E:firstIndex o h+2*S v=trailEnd o m) by (unfold trailEnd,firstIndex in *;lia).
 exists v. split;[reflexivity|]. split;[exact (conj (proj1 B) D)|]. split;[exact H|]. split;[exact E|].
 split;[apply (list_fits o);unfold trailEnd in E;lia|]. intro l. rewrite <-E. apply left_split.
 pose proof (list_count o m) as Z. fold k in Z. unfold trailEnd in E. lia.
Qed.
(* The pass. The first word is wide, or its head has lost one object; the rest follows by trail_rest. *)
Theorem trail_pass o m l h t g R c : let k:=S m+2 in let a:=firstIndex o h in let i:=a-2 in
 2*h+4<=cntA m o -> expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> (capK k<=tokJ k i (t+1))%Z ->
 (4*2^pK k<=3840*Yq k i (2+t))%Z \/ exactRoom k i t g /\ (lin3e93_sweep.p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z ->
 TrL k a t g [] R (leftFrom k a l) c ->
 exists lean os dst,c -[tm]->* dst /\ tailAt o m l os R dst /\
 lastGap k i t g (tailSeedO o m+1) (turnsLeftO o m h) os lean /\ ((4*2^pK k<=3840*Yq k i (2+t))%Z -> lean=false).
Proof.
 intros k a i N E P C Room Start. assert (K:3<=k) by (unfold k;lia).
 pose proof (proj1 (TrS_exp k K _ _ _ _ _ _ Start)) as A4.
 destruct (tail_turns o m h ltac:(fold a;lia) N) as (v & U & (B1 & Bs) & At & End & Fit & Rest). fold k a i in Bs,At,End,Fit,Rest.
 rewrite U,Rest in *. rewrite <-End in Start. unfold tailAt. fold k. rewrite <-End. clear U Rest End. set (b:=tailSeedO o m) in *. set (y:=tailOffsetO o m) in *.
 pose proof (count_before k b y K B1 Bs v i t At E P) as M. set (d:=final_count (cqK k) (start_at k y) b v) in *.
 pose proof (counts_cross k b y K B1 Bs v i At ltac:(fold d;unfold expOK in *;lia)) as X. fold d in X.
 destruct (counts_bracket k b y K B1 Bs v) as (M1 & _). fold d in M1.
 set (l0:=leftFrom k (a+2*S v) l) in *.
 replace (2*S v) with (2+2*v) in Start by lia. rewrite residual_app in Start.
 assert (E1:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (Ei:a+2-2=i+2) by (unfold i;lia).
 assert (Go:forall o0 mid,c -[tm]->+ mid -> TrL k (a+2) (d+1) (L6K k) [o0] R (residual k (a+2) (2*v) l0) mid ->
  exists os' dst,c -[tm]->* dst /\ seriesL k (d+1) (b+1) (S v) os' /\ TrL k (a+2*S v) (b+1) (L6K k) (os'++[o0]) R l0 dst).
 { intros o0 mid Run Mid. destruct (trail_rest k b (d+1) y K B1 Bs R l0 [o0] v (a+2) 1 [] mid ltac:(lia) ltac:(lia)
    ltac:(replace (a+2+2*v-1) with (a+2*S v-1) by lia;exact Fit) ltac:(fold d;unfold expOK in *;lia) ltac:(rewrite Ei;exact (proj2 X)) (baseL k (d+1) ltac:(lia)) Mid)
    as (os' & dst & Run2 & L2 & End).
   exists os',dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run) Run2)|]. split;[exact L2|].
   replace (a+2*S v) with (a+2+2*v) by lia. exact End. }
 assert (Fa:lin3e78_old.fits k (S a)) by (unfold lin3e78_old.fits in *;lia).
 assert (Full:(4*2^pK k<=3840*Yq k i (2+t))%Z -> (tokJ k (i+2) (t+2)<=14)%Z).
 { intro F. apply (full_Y k K (i+2) (t+2) ltac:(unfold expZ,expOK in *;lia)).
   rewrite (Nat.add_comm t 2),(lin3e105_model.Yq_shift k i (2+t) E). lia. }
 destruct (Nat.le_gt_cases (d+2) t) as [T|T];[|destruct (Z.le_gt_cases (tokJ k (i+2) (d+3)) 14) as [F|F]].
 1,2: destruct (pair_word k a t d g [] R _ c K Fa M1 X E1 C ltac:(first [left;exact T|right;split;[exact M|exact F]]) Start) as (o0 & mid & Run & Em & Mid);
  destruct (Go o0 mid Run Mid) as (os' & dst & Run2 & L2 & End);
  exists false,(os'++[o0]),dst; (split;[exact Run2|split;[exact End|split;[|reflexivity]]]); exists d,o0,os'; exact (conj eq_refl (conj M1 (conj M (conj Em L2)))).
 assert (Et:t=d+1) by lia. replace (d+3) with (t+2) in F by lia.
 destruct Room as [Fl|(Room & Low)];[apply Full in Fl;lia|].
 destruct (lean_lands k i d K M1 ltac:(unfold expOK in *;lia) X ltac:(replace (d+3) with (t+2) by lia;exact F)) as (p & Pp & Hp & Bt & Lo & Hi).
 destruct (tight_gaps k i t g) as (J & Z).
 assert (Sm:S d=t) by lia.
 destruct (lean_step k K a t d p g [] R _ c Fa ltac:(lia) Hp (proj2 Pp) (proj2 X) Lo Hi ltac:(fold i;rewrite Sm,J;replace (d+3) with (t+2) by lia;exact Room) Start) as (mid & Run & Mid).
 destruct (Go _ mid Run Mid) as (os' & dst & Run2 & L2 & End).
 exists true. do 2 eexists. split;[exact Run2|]. split;[exact End|]. split;[|intro Fl;apply Full in Fl;lia].
 split;[|exact (conj F Low)]. unfold seriesT. fold i. unfold leanT. cbv zeta. rewrite Sm,J,Z. replace (d+3) with (t+2) in * by lia.
 exists p,(Z.to_N (tokJ k (i+2) (t+2))),os'. split;[reflexivity|]. split;[lia|]. split;[exact Pp|]. split;[exact Bt|]. rewrite <-Et in L2. exact L2.
Qed.
End lin3h94_pass.
