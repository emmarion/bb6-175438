(* 9 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e131_to_f79_base e134_to_i06_rear
 e15_to_e17_bval e17_to_e54_endl e22_to_e57_ev e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e478_to_e478_gen e478_to_f03_fits
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range f10_to_f10_stage.
From L3 Require lin3v09_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e708_spacing.
Import List lin3e134_fast lin3e478_ratio lin3e478_gen.
Local Open Scope nat_scope.
Fixpoint spaced d n (ms:list (nat*option nat)) :=
 match ms with []=>True | (m,_)::tl=>m+d<=n /\ spaced 3 (m+1) tl end.
Lemma gen_space c p v : forall x a l,
 bracket c x a ->
 (forall d n,a+d<=n -> spaced d n (map fst l)) ->
 let out:=genR c p (x+8) v a (1021^Z.of_nat a) l in
 forall d n,final_count c x a v+d<=n -> spaced d n (map fst out).
Proof.
 induction v as [|v IH];intros x a l B H out;[exact H|].
 pose proof (next_bracket _ _ _ B) as J.
 set (j:=a+stride c x a) in *.
 assert (Q:a+4<=j<=a+5) by (unfold j,stride;destruct (_ <? _)%Z;lia).
 unfold out. cbn [genR final_count]. rewrite (choose _ _ _ J 8 a ltac:(lia)).
 apply IH;[exact J|]. intros d n D. cbn [map fst spaced].
 split;[exact D|apply H;lia].
Qed.
End lin3e708_spacing.

Module lin3f11_walk.
Import lin3e35_kap lin3e37_lean lin3e108_l1s lin3e708_shape.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Inductive seriesW k G n : nat -> nat -> list obL -> Prop :=
| baseW m o : 1<=m -> m+1<=n -> emitted k G n m o ->
 seriesW k G n (m+1) 1 [o]
| extendW t u tail m o : seriesW k G n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 seriesW k G n (m+1) (S u) (o::tail).
End lin3f11_walk.

Module lin3f11_trail.
Import Arith List ZArith NArith Lia lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e108_l1s lin3e94_trunc lin3e708_power lin3e708_shape
 Individual62 ES_v3 lin3e134_fast lin3e708_spacing lin3e478_ratio lin3e478_seed lin3e478_moves lin3e705_trail lin3f01_tight lin3f11_walk ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem one_full k i n G m ms :
 3<=k -> m+1<=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,None)::ms) ->
 emitted k G n m (emit k i n G m None) /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T.
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 cbn [trlOK] in T.
 destruct T as (M & B & A & Next). split;[|split;[unfold expOK in *;lia|auto]].
 replace (m+3) with (S (m+2)) in Y,A by lia.
 destruct (full_price k (i+2) (m+2) K ltac:(lia) Y B A) as (D & R).
 unfold emit,objT. replace (m+3) with (S (m+2)) by lia.
 apply long_unit;[exact D|exact R| |].
 + apply markers_paid with (n:=n);try assumption;lia.
 + rewrite length_map,length_seq. lia.
Qed.
Lemma trail_extendW k G n ms :
 3<=k ->
 forall i t u os,
 seriesW k G n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesW k G n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendW _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem trail_seriesW k i n G m a ms :
 3<=k -> spaced 1 n ((m,a)::ms) -> (m+2<=n \/ a=None) -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z -> trlOK k i n G ((m,a)::ms) ->
 seriesW k G n (trlN n ((m,a)::ms)) (S (length ms)) (trlO k i n G [] ((m,a)::ms)).
Proof.
 intros K (V & W) S E C T.
 assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
 assert (Q:emitted k G n m (emit k i n G m a) /\
  expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
  trlOK k (i+2) (m+1) (L6K k) ms).
 { destruct S as [S|S].
   - exact (one_emitted k i n _ m a ms K S E C T).
   - subst a. exact (one_full k i n _ m ms K ltac:(lia) E C T). }
 destruct Q as (D & X & Y & R).
 pose proof (baseW k G n m _ M V D) as H.
 pose proof (trail_extendW k G n ms K _ _ _ _ H W X Y R) as P.
 destruct a;exact P.
Qed.
Lemma plan_head k y a v :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 exists tl,plan k y v=(firstCount k y a v,firstTag k y a v)::tl.
Proof.
 intros A B. destruct (all_schedules k y a v A B) as (_ & _ & (tl & E) & _).
 exists (List.map fst tl). unfold plan. rewrite E. reflexivity.
Qed.
Lemma plan_spaceW k y a v n :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 firstCount k y a v+1<=n -> spaced 1 n (plan k y v).
Proof.
 intros A B N. unfold firstCount in N. unfold plan,endW. cbn [genR].
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0)%Z with 1%Z in T. unfold start_at in *. rewrite T.
 refine (gen_space _ _ _ _ _ _ B _ 1 n N).
 intros d j J. cbn [spaced List.map fst]. auto.
Qed.
Theorem plan_seriesW k y b v i n G :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 firstCount k y b v+1<=n ->
 (firstCount k y b v+2<=n \/ firstTag k y b v=None) ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 seriesW k G n (b+1) (S v) (trlO k i n G [] (plan k y v)).
Proof.
 intros K B A T S Z E L C.
 assert (R:firstRoom k y b v n).
 { destruct S as [S|S];[exact (slack_room _ _ _ _ _ S)|exact (full_room _ _ _ _ _ S)]. }
 pose proof (tight_ready k y b v i n G K B A T R Z E L) as Ok.
 pose proof (plan_spaceW k y b v n B A T) as Sp.
 pose proof (plan_length k y v) as D.
 pose proof (last_count k y b v n B A) as Last.
 destruct (plan_head k y b v B A) as (tl & P). rewrite P in *.
 cbn [length] in D.
 pose proof (trail_seriesW k i n G _ _ tl K Sp S E C Ok) as H.
 rewrite Last in H. replace (length tl) with v in H by lia. exact H.
Qed.
End lin3f11_trail.

Module lin3e709_render.
Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e708_shape lin3e331_unit lin3e51_sweepv lin3e709_body lin3e709_stage lin3b2_rle lin3e20_zone lin3e9_inv
 lin3e108_l1 lin3e12_ret lin3e17_val lin3d31_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition wordSide k o := objsV [view k o].
Lemma render_word k G n m o os R :
 3<=k -> emitted k G n m o ->
 den (runsL k (o::os) R) 0inf=
 wordSide k o (trailR (pending o) (den (runsL k os R) 0inf)).
Proof.
 intros K D. pose proof (proj1 (large_scale k K)) as U.
 destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - unfold wordSide,view. cbn [runsL fst snd pending core lastG objsV].
   unfold runsA. rewrite trRuns_den,endRuns_den,trailRuns_den,dts_train by (unfold PK;lia). reflexivity.
 - unfold wordSide,view. cbn [runsL pending core lastG objsV].
   unfold leanRuns. rewrite trailRuns_den,trRuns_den,endRuns_den,trailRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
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

Module lin3i39_walk.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep lin3f10_guard lin3e714_reserve.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma markers_Y r Y j h B xs g :
 rOK r -> (64<=Y)%Z -> j<>KV ->
 forall q b s,64<=q ->
 (forall x,q<=x<=q+length xs -> (BQ x<=B)%Z) ->
 Forall (fun g=>(B<=Z.of_N g<=64*Y)%Z) (xs++[g]) ->
 lin3e714_reserve.margin r Y j h q b s ->
 exists d,vtrain s (xs++[g])=Some d /\ lin3e714_reserve.margin r Y j h (q+length xs+1) (rN g) d.
Proof.
 intros R0 Y0 J. induction xs as [|x xs IH];intros q b s Q Bd F M.
 - cbn [length app vtrain] in *. inversion F as [|? ? (Lo & Hi) T];subst.
   assert (C:(mkGc j b q<=Z.of_N g)%Z).
   { pose proof (BQ_ge q). pose proof (Bd q ltac:(lia)). unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];(clear - H H0 Lo Q;lia). }
   destruct (marker_r r Y j h q b s g R0 Y0 Q J M C Hi) as (a & E & A).
   exists a. rewrite E. split;[reflexivity|]. replace (q+0+1) with (S q) by lia. exact A.
 - cbn [length app] in *. inversion F as [|? ? (Lo & Hi) T];subst.
   assert (C:(mkGc j b q<=Z.of_N x)%Z).
   { pose proof (BQ_ge q). pose proof (Bd q ltac:(lia)). unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];(clear - H H0 Lo Q;lia). }
   destruct (marker_r r Y j h q b s x R0 Y0 Q J M C Hi) as (a & E & A).
   destruct (IH (S q) (rN x) a ltac:(lia) ltac:(intros y Hy;apply Bd;lia) T A) as (d & V & D).
   exists d. cbn [vtrain]. rewrite E. split;[exact V|].
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia. exact D.
Qed.
Definition entryR r Y (b:bool) q c :=
 if b then lin3e714_reserve.margin r Y K1 0 q c else lin3e714_reserve.margin r Y KE 1 q c.
End lin3i39_walk.

Module lin3f12_gap.
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3k_phi lin3e0_fastphi lin3e55_even.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition resM (b:bool) (xs:list N) (g:N) :=
 if b then match xs with []=>4+rN g mod 2 | _=>rN g end else rN g.
Lemma six_gap k : N.of_nat (6*Lp (PK k))=L6K k.
Proof. rewrite <-LpN_nat6,N2Nat.id,LpF_eq. reflexivity. Qed.
End lin3f12_gap.

Module lin3x04_series.
(* In normalized size q the physical size is q+1 only at KE with
   head zero. Every legal entrance starts with correction zero.
   After the closing payment the next marker removes the difference
   between coming from KV and coming from KE. *)
Import lin3e714_reserve lin3e111_marg lin3e35_kap lin3e37_lean lin3e707_token lin3e707_cost lin3e108_l1s lin3e707_train lin3e708_shape lin3e331_unit
 lin3e709_body lin3e709_stage lin3b2_rle lin3e9_inv lin3e93_sweep lin3e709_render lin3f10_guard lin3f10_stage lin3e105_skel lin3e709_walk lin3f11_walk.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation StepM := lin3f79_base.StepOKL.
Definition phaseX r k (x:nat) (f:bool) q := if f then snugR r k KE x q 2 else snugR r k K1 (1-x) q 2.
Definition startQ x (f:bool) q := q+(if f then 1-x else 0).
Definition endQ x (f:bool) q := q+(if f then 4 else 3)-x.
Lemma phase_bounds x f q : x<=1 -> q<=startQ x f q<=q+1 /\ q+2<=endQ x f q<=q+4.
Proof. unfold startQ,endQ. destruct f;lia. Qed.
Definition phaseQ r Y x (f:bool) q :=
 margin r Y (if f then KE else K1) (if f then x else 1-x) (startQ x f q).
Lemma start_phase r k x f q s : (x=0 -> f=false) -> phaseX r k x f q s ->
 phaseQ r (p4 (PK k)) x f q 2 s.
Proof.
 intros F H. unfold phaseQ,startQ.
 assert (Z:(if f then 1-x else 0)=0) by (destruct x;[rewrite (F eq_refl)|destruct f];lia).
 rewrite Z,Nat.add_0_r. destruct f;exact H.
Qed.
Lemma close_gap r Y x b q s g :
 x<=1 -> rOK r -> (64<=Y)%Z -> 64<=q -> (BQ (startQ x b q)<=Z.of_N g<=64*Y)%Z ->
 phaseQ r Y x b q 2 s ->
 exists d,vend s true g=Some d /\ margin r Y (if b then KV else KE) x (endQ x b q) (rN g) d.
Proof.
 intros X R C Q (L & U) H.
 refine (end_r r Y (if b then KE else K1) (if b then x else 1-x) (startQ x b q) s g _ _ _ R C ltac:(unfold startQ;lia)
   ltac:(destruct b;discriminate) H L U _).
 destruct x as [|[|x]];[destruct b|destruct b|lia];
   unfold startQ,endQ;cbn [kend flipH Nat.eqb orb Nat.sub Nat.ltb Nat.leb];do 3 f_equal;lia.
Qed.
Lemma word_readX r k G n m o x f q s : x<=1 -> rOK r -> 3<=k -> 64<=q -> q+PK k+2<=ceiling k ->
 emitted k G n m o -> phaseQ r (p4 (PK k)) x f q 2 s ->
 exists d,vobj s (view k o)=Some d /\
 snugR r k (if f then KV else KE) x (endQ x f (q+length (core k o))) 1 d.
Proof.
 intros X R K Q C D F.
 destruct (large_scale k K) as (P & A & B).
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & Rs & J & _).
 assert (S:forall w,w<=q+PK k+1 -> startQ x f w<=ceiling k)
   by (intros;unfold startQ;destruct f;lia).
 destruct (core_read_r r k G n m o (if f then KE else K1) (if f then x else 1-x) (startQ x f q) s R K ltac:(destruct f;discriminate)
   ltac:(unfold startQ;lia) ltac:(unfold startQ;destruct f;lia) D F) as (a & E & G1).
 replace (startQ x f q+length (core k o)) with (startQ x f (q+length (core k o))) in G1
   by (unfold startQ;lia).
 pose proof (small_cost (P0K k) _ ltac:(lia) (S (q+length (core k o)) ltac:(lia))).
 unfold view. cbn [vobj]. rewrite E,<-Rs. exact (close_gap r (p4 (PK k)) x f (q+length (core k o)) a (lastG o) X R ltac:(lia) ltac:(lia) ltac:(lia) G1).
Qed.
(* The same marker calculation applies between complete words and
   before a partial final word, where the reserve has been increased. *)
Lemma read_markers r k x (b:bool) q xs g Y s :
 x<=1 -> rOK r -> 3<=k -> 64<=q -> q+length xs+4<=ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (p4 (P0K k)<=Z.of_N g<=64*Y)%Z ->
 margin r Y (if b then KV else KE) x (endQ x b q) 1 s ->
 exists d,vtrain s (xs++[g])=Some d /\
 phaseQ r Y x (negb b) (q+length xs+3) (lin3f12_gap.resM b xs g) d.
Proof.
 intros X R K Q C Bx Yp G M.
 destruct (large_scale k K) as (A & P & H).
 assert (Y0:(64<=Y)%Z) by lia.
 assert (Bd:forall y,y<=q+length xs+4 -> (BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold ceiling in C. lia. }
 assert (F:Forall (fun g=>(p4 (P0K k)<=Z.of_N g<=64*Y)%Z) (xs++[g])).
 { apply Forall_app. split;[revert Bx;apply Forall_impl;intros a (U & V);lia|constructor;[lia|constructor]]. }
 unfold phaseQ,startQ,endQ in *. destruct b;cbn [negb lin3f12_gap.resM] in *.
 - pose proof (Bd (q+4-x) ltac:(lia)).
   assert (Open:forall y,(p4 (P0K k)<=Z.of_N y<=64*Y)%Z ->
     exists a,vmk s y=Some a /\ margin r Y K1 (1-x) (q+3) (4+rN y mod 2) a).
   { intros y Gy. destruct (unwrap_r r Y x (q+4-x) s y R Y0 ltac:(lia) M ltac:(lia) ltac:(lia)) as (a & E & V).
     exists a. split;[exact E|].
     replace (flipH x) with (1-x) in V by (destruct x as [|[|x]];[reflexivity|reflexivity|lia]).
     replace (if Nat.eqb x 1 then q+4-x else q+4-x-1) with (q+3) in V
       by (destruct x as [|[|x]];cbn [Nat.eqb];lia). exact V. }
   rewrite Nat.add_0_r. destruct xs as [|y xs];cbn [app length vtrain] in *.
   + destruct (Open g G) as (a & E & V). exists a. rewrite E,Nat.add_0_r. auto.
   + inversion F as [|? ? Yg T];subst. destruct (Open y Yg) as (a & E & V).
     rewrite E. replace (q+S (length xs)+3) with (q+3+length xs+1) by lia.
     exact (lin3i39_walk.markers_Y r Y K1 (1-x) (p4 (P0K k)) xs g R Y0 ltac:(discriminate)
       (q+3) _ a ltac:(lia) ltac:(intros z Hz;apply Bd;lia) T V).
 - replace (q+length xs+3+(1-x)) with (q+3-x+length xs+1) by lia.
   exact (lin3i39_walk.markers_Y r Y KE x (p4 (P0K k)) xs g R Y0 ltac:(discriminate)
     (q+3-x) _ s ltac:(lia) ltac:(intros z Hz;apply Bd;lia) F M).
Qed.
(* whole words only; the object that the base stands for is not in the list *)
Inductive seriesL k n : nat -> nat -> list obL -> Prop :=
| baseL : 1<=n -> seriesL k n n 1 []
| extendL t u tail m o : seriesL k n t u tail -> 1<=m -> m+3<=t -> emitted k (L6K k) t m o -> seriesL k n (m+1) (S u) (o::tail).
Lemma lateL_bound k n t u os : seriesL k n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.
Lemma runsL_snoc k o os R : runsL k (os++[o]) R=runsL k os (runsL k [o] R).
Proof. induction os as [|a os IH];[reflexivity|]. cbn [app runsL] in *. destruct a;rewrite IH;reflexivity. Qed.
(* The normalized size plus the outstanding words and date is
   constant. The longest prefix fits whenever the endpoint fits. *)
Theorem words_walk x r k n t u os : x<=1 -> rOK r -> 3<=k -> seriesL k n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n<=ceiling k+t+PK k -> phaseQ r (p4 (PK k)) x f q 2 s ->
 exists d w obj len,StepM s obj len d /\ phaseQ r (p4 (PK k)) x (lastSide f u) w 2 d /\
 q<=w /\ w+PK k+3+t=q+u*(PK k+3)+n /\
 (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X R K H. induction H as [N|t u os m o H IH M N D];intros f q s Q C F.
 - assert (U:lastSide f 1=f) by (unfold lastSide;destruct f;reflexivity).
   exists s,q. do 2 eexists. split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|].
   rewrite U. split;[exact F|]. split;[lia|]. split;[lia|]. intro T. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *. destruct (lateL_bound _ _ _ _ _ H) as (Bd & U1).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (word_readX r k _ _ _ o x f q s X R K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,app_length in I. cbn [length] in I. destruct (last_gap k K) as (G & Rs).
   destruct (read_markers r k x f (q+length (core k o)) xs (L6K k) _ a X R K
     ltac:(lia) ltac:(lia) B (Z.le_refl _) G A) as (d & V & T).
   assert (Z:lin3f12_gap.resM f xs (L6K k)=2)
     by (unfold lin3f12_gap.resM;destruct f;[destruct xs;[cbn [length] in I;lia|]|];exact Rs).
   rewrite Z in T. rewrite <-Y in V.
   destruct (IH (negb f) (q+length (core k o)+length xs+3) d ltac:(lia) ltac:(lia) T) as (e & w & obj & len & L0 & Uu & W & J & Eq).
   exists e,w. do 2 eexists.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ E) (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _
   (lin3f79_base.vtrainC_okL _ _ _ V) L0))|].
   rewrite nextSide. split;[exact Uu|]. split;[lia|]. split;[lia|].
   intro Rr. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Lemma seriesW_words k G n t u os : seriesW k G n t u os -> exists m o pre,os=pre++[o] /\ m+1<=n /\ emitted k G n m o /\ seriesL k (m+1) t u pre.
Proof.
 induction 1 as [m o M N D|t u os m o H (m0 & o0 & pre & -> & N0 & D0 & L) M N D].
 - exists m,o,(@nil obL). split;[reflexivity|]. split;[exact N|]. split;[exact D|]. constructor. lia.
 - exists m0,o0,(o::pre). split;[reflexivity|]. split;[exact N0|]. split;[exact D0|]. exact (extendL _ _ _ _ _ _ _ L M N D).
Qed.
Theorem wide_walkX r k G n t u os x : x<=1 -> rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,(x=0 -> f=false) -> 64<=q -> q+u*(PK k+3)+n<=ceiling k+t -> phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepM s obj len d /\ snugR r k (if b then KV else KE) x (endQ x b w) 1 d /\
  q+u*(PK k+3)<=w+3 /\ Forall (broad k) xs /\
  w+length xs+3+t=q+u*(PK k+3)+n /\
  (forall R,den (runsL k os R) 0inf=obj (lin3e9_inv.trailR (xs++[G]) (den R 0inf))).
Proof.
 intros X R K H f q s Xf Q C F b.
 destruct (seriesW_words _ _ _ _ _ _ H) as (m & o & pre & -> & N & D & L).
 destruct (lateL_bound _ _ _ _ _ L) as (Bd & _).
 destruct (words_walk x r k _ _ _ _ X R K L f q s Q ltac:(lia) (start_phase _ _ _ _ _ _ Xf F))
   as (d & w & obj & len & St & A & W & I & Eq). fold b in A.
 destruct (word_readX r k G n m o x b w d X R K ltac:(lia) ltac:(lia) D A) as (e & E & Lv).
 destruct (emission_counts _ _ _ _ _ D) as (_ & _ & Lc & J & xs & Y & B).
 rewrite Y,length_app in J. cbn [length] in J.
 exists e,(w+length (core k o)),xs. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ St (lin3f79_base.full_motionL _ _ _ _ E))|].
 split;[exact Lv|]. split;[lia|]. split;[exact B|]. split;[lia|].
 intro T. rewrite runsL_snoc,Eq,(render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
Qed.
End lin3x04_series.

Module lin3v21_tight.
Import List lin3e105_skel lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s lin3e708_lean
 lin3e708_shape lin3e708_spacing lin3e478_ratio lin3e478_seed lin3e478_moves lin3e705_trail lin3f01_tight lin3f11_trail lin3v09_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma tight_gaps k i n (G:N) : nth n (GsT k i n G) 0%N=G /\ skipn (S n) (GsT k i n G)=[].
Proof.
 unfold GsT. split.
 - rewrite app_nth2 by (rewrite length_map,length_seq;lia).
   rewrite length_map,length_seq,Nat.sub_diag. reflexivity.
 - apply skipn_all2. rewrite length_app,length_map,length_seq. cbn [length]. lia.
Qed.
Theorem one_tight k i n G m p ms :
 3<=k -> S m=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,Some p)::ms) ->
 let t:=tokJ k (i+2) (m+3) in
 (1<=m /\ P0K k<=p<PK k /\ broad k (Z.to_N t-2)%N /\ (14<t)%Z) /\
 leanT k i n m p G=OLean p (PK k-p-1) (Z.to_N t) (Z.to_N (Z.of_N G-4*((t-14)/3)-12)) [] /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T t. subst n.
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 cbn [trlOK] in T.
 destruct T as (M & _ & H & U & B & Lo & Hi & _ & Next).
 assert (P:1<=p) by (unfold hK in H;destruct (Nat.odd k);lia).
 assert (A:(14<tokJ k (i+2) (m+3)<capK k)%Z).
 { split.
   - pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia.
   - eapply Z.le_lt_trans;[exact Hi|]. apply small_lean;lia. }
 destruct (lean_token k (i+2) (m+3) K ltac:(lia) Y A) as (Price & W & _).
 pose proof (lean_floor _ _ _ _ P Price Hi) as Floor.
 split;[split;[exact M|split;[lia|split;[|exact (proj1 A)]]]|split;[|split;[unfold expOK in *;lia|auto]]].
 - unfold mark in W. rewrite Z2N.inj_sub in W by lia. exact W.
 - unfold leanT. cbv zeta. destruct (tight_gaps k i (S m) G) as (J & Z). rewrite J,Z. reflexivity.
Qed.
Lemma gap_res (g:N) (x:Z) : (0<=Z.of_N g-4*x-12)%Z -> lin3e105_skel.rN (Z.to_N (Z.of_N g-4*x-12))=lin3e105_skel.rN g.
Proof.
 intro H. unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod,Z2N.id by lia.
 replace (Z.of_N g-4*x-12)%Z with (Z.of_N g+(-x-3)*4)%Z by lia. apply Z_mod_plus_full.
Qed.
Inductive seriesT k (g:N) n : nat -> nat -> list obL -> Prop :=
| baseT m p t : 1<=m -> m+1=n -> P0K k<=p<PK k -> broad k (t-2)%N ->
 seriesT k g n (m+1) 1 [OLean p (PK k-p-1) t g []]
| extendT t u tail m o : seriesT k g n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 seriesT k g n (m+1) (S u) (o::tail).
Lemma trail_extendT k g n ms :
 3<=k ->
 forall i t u os,
 seriesT k g n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesT k g n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendT _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem plan_seriesT k y b v i n G p :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 firstCount k y b v+1=n -> firstTag k y b v=Some p ->
 (firstRoom k y b v n \/ exactRoom k i n G) ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 seriesT k (Z.to_N (Z.of_N G-4*((tokJ k (i+2) (n+2)-14)/3)-12)) n (b+1) (S v)
  (trlO k i n G [] (plan k y v)) /\ (14<tokJ k (i+2) (n+2))%Z.
Proof.
 intros K B A T Tg R Z E L C.
 pose proof (exact_ready k y b v i n G K B A ltac:(lia) R Z E L) as Ok.
 pose proof (plan_spaceW k y b v n B A ltac:(lia)) as Sp.
 pose proof (plan_length k y v) as D.
 pose proof (last_count k y b v n B A) as Last.
 destruct (plan_head k y b v B A) as (tl & P). rewrite P in *. rewrite Tg in *.
 set (m:=firstCount k y b v) in *.
 cbn [length] in D. destruct Sp as (V & W).
 destruct (one_tight k i n G m p tl K ltac:(lia) E C Ok) as ((M & Pp & Bt & T14) & El & X & Yc & Rn).
 cbn [trlO]. rewrite El.
 replace (m+3) with (n+2) in * by lia.
 pose proof (baseT k (Z.to_N (Z.of_N G-4*((tokJ k (i+2) (n+2)-14)/3)-12)) n m p _ M T Pp Bt) as H.
 pose proof (trail_extendT k _ n tl K _ _ _ _ H W X Yc Rn) as Q.
 cbn [trlN] in Last. rewrite Last in Q. replace (1+length tl) with (S v) in Q by lia. exact (conj Q T14).
Qed.
End lin3v21_tight.
