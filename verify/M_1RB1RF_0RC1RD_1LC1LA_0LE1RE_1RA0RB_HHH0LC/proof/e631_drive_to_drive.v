(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d28_to_d44_partial d40_to_r20_jumpc e106_to_e194_cut
 e17_to_f74_low e184_to_e227_upper e185_to_e650_third e197_to_e213_contact e213_to_e220_choice e229_to_e302_slope e22_to_e55_even e234_to_h08_back
 e246_to_i25_sizes e249_end_to_fall e252_to_e391_range e292_to_e348_band e292_to_e624_price e293_to_e347_tail e30_to_e40_chk e39_to_w08_pow
 e426_to_f44_endv e491_to_e706_join e610_to_h07_all e77_to_perf_ta e84_to_zq_form e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e631_pass.
Import lin3r_rules lin3d25_train lin3e213_contact lin3e213_train lin3e216_room lin3e38_lvk lin3e51_wake lin3e93_sweep.
Lemma run_markers q p d B l s :
 10<=p -> p+3<=q<=3*p ->
 (p4 q<=2*d /\ 2*d<3*p4 q)%Z -> ready q d B ->
 exists last,point q d B l (trainR (dts p) s) -[tm]->* last /\
    tailState q p d B l s last.
Proof.
 intros P Q (L & U) Ready.
 assert (A:10<=p /\ p<=q<=3*p) by lia.
 pose proof (base_range q).
 assert (D:(2*value q d<3*p4 q)%Z) by (unfold value;lia).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Scale. rewrite !fourS in Scale.
 assert (ScaleR:reserve q p d /\ 28*q+36<=lin3e213_train.gap (p-1)).
 { pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (gapZ (p-1)) as Y. replace (S (p-1)) with p in Y by lia.
   unfold reserve,value. lia. }
destruct p as [|p];[lia|]. replace (S p-1) with p in ScaleR by lia.
   destruct (across_train q p d B l s _ (conj (proj1 ScaleR) (conj Ready eq_refl)) (proj2 ScaleR))
    as (mid & last & Run & _ & Step & Tail).
   exists last. exact (conj (evstep_trans _ _ _ _ Run Step) Tail).
Qed.
End lin3e631_pass.

Module lin3e631_price.
Import lin3e136_gap lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e240_guard lin3e242_limit lin3e242_fall lin3e249_fall
 lin3e249_guard lin3e249_room lin3e631_death lin3e246_mass lin3e249_pass lin3e249_end lin3e249_range lin3e190_merge lin3b1_jump lin3t_round
 lin3r20_round lin3e292_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition windowPay p q y := p4 (p+q)+2<=y<=8192*p4 (p+q).
Lemma B_window q p D B :
 scales4 q (S p) -> p4 q<=2*D -> 2*D<3*p4 q -> Z.of_nat B<=256*p4 q ->
 windowPay p q (credit4 q (S p) D B).
Proof.
 intros A L U M. pose proof (proj1 A). pose proof (proj2 A).
 pose proof (ending_bounds q (S p) _ A (wake_band q D ltac:(destruct A as [_ F];lia) L U)) as E.
 pose proof (frozen_cells (S p) H).
 pose proof (compare_p4 q (p+q) ltac:(lia)).
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 unfold windowPay,credit4,finalSize in *. change (2+(S p+q))%nat with (S (S (S (p+q)))) in *. rewrite ?fourS in *. lia.
Qed.
Lemma V_window q p D B :
 scales5 q (S p) -> p4 q<=2*D -> 2*D<3*p4 q -> Z.of_nat B<=256*p4 q ->
 windowPay p q (token5 q (S p) D B).
Proof.
 intros A L U M. pose proof A as [[J K] _].
 assert (W:within5 q (value q D)).
 { pose proof (scale_square q ltac:(lia)). pose proof (base_range q). unfold within5,value. nia. }
 destruct (train5_bounds _ _ _ A W) as (_ & X & Y).
 assert (G:forall f,lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { intro f. unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 pose proof (p4_Lp (S p)).
 pose proof (compare_p4 q (p+q) ltac:(lia)).
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 unfold windowPay,token5,word5,endV5,final5. rewrite G.
 change (S p+q)%nat with (S (p+q)) in *. rewrite ?fourS in *. lia.
Qed.
Lemma D_window q p D B :
 scales4 q (S (S p)) -> p4 q<=2*D -> 2*D<3*p4 q -> Z.of_nat B<=256*p4 q ->
 windowPay p q (deathPay q (S (S p)) D B).
Proof.
 intros A L U M. pose proof A as [J K].
 assert (H:p4 q<=3*value q D).
 { pose proof (scale_square q ltac:(lia)). pose proof (base_range q). unfold value. nia. }
 pose proof (proj2 (train_lower _ _ _ A H)) as X.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q (S (S p)) D ltac:(lia) ltac:(unfold value;lia)) as Y.
 pose proof (mass_formula (S (S p))).
 pose proof (compare_p4 q (p+q) ltac:(lia)).
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 unfold windowPay,deathPay,trainOut in *.
 change (S (S p)+q)%nat with (S (S (p+q))) in *. rewrite ?fourS in *. lia.
Qed.
End lin3e631_price.

Module lin3e631_table.
Import lin3r_rules lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3r_round lin3e240_guard lin3e626_kind lin3e242_limit lin3e249_guard
 lin3e249_room lin3e77_real lin3e631_shape lin3e631_death lin3e631_price lin3e631_frozen lin3e631_pass lin3e293_walk lin3e292_return lin3e9_inv
 lin3e9_ret lin3e20_asc lin3b2_rle lin3e25_body lin3d28_dd lin3m2_ahalf lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Definition sentEven src l Bs s p q :=
 let a:=evenKind s in let e:=evenWidth s p q in
 exists R R0 Us b y, suffix a e=den R 0inf /\ ge2 Us /\ (2<=b)%N /\
 payBand p q y /\ src -[tm]->+ Walk l (Us++Bs) b R0 /\
 gapsR Us ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=[S0]^^y *> den R 0inf.
Lemma pay_window p q y :
 windowPay p q (Z.of_N y) -> (2<=y)%N /\ payBand p q (N.to_nat (y-2)).
Proof.
 intro A. pose proof (four_pos (p+q)). unfold windowPay,payBand in *. lia.
Qed.
Lemma send_back o e src l Bs s p q a :
 afterWord o e=suffix (evenKind s) (evenWidth s p q) ->
 windowPay p q (Z.of_nat a) ->
 src -[tm]->+ backState o e (ls l (btoks Bs)) a -> sentEven src l Bs s p q.
Proof.
 intros E A U. assert (Y:Z.of_N (N.of_nat a)=Z.of_nat a) by lia. rewrite <-Y in A.
 destruct (pay_window _ _ _ A) as [L V].
 destruct (as_walk o e l Bs (N.of_nat a) L) as (R & R0 & Us & b & F & Ge & B & Run & G).
 rewrite Nat2N.id in Run. rewrite Run in U.
 exists R,R0,Us,b,(N.to_nat (N.of_nat a-2)). rewrite E in F.
 exact (conj F (conj Ge (conj B (conj V (conj U G))))).
Qed.
Theorem even_table s p q D B l Bs :
 evenReady s p q -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 (Z.of_nat B<=256*p4 q)%Z ->
 sentEven (point q D B (ls l (btoks Bs)) (suffix s p)) l Bs s p q.
Proof.
 intros [S1 [L U]] [G H] A M.
 destruct s.
 - contradiction.
 - assert (S0:scales4 q (S (S p))) by (unfold scales4;lia).
   rewrite death_markers.
   destruct (run_markers q (S (S p)) D B (ls l (btoks Bs)) (Dd *> 0inf)
      ltac:(lia) ltac:(lia) (conj G H) A) as (c & Run & Tail).
   destruct (death_finish q (S (S p)) D B _ _ ltac:(lia) Tail) as (a & _ & E & V).
   refine (send_back true (3+(S (S p)+q)) _ _ _ _ _ _ a _
      _ (evstep_progress_trans _ _ _ _ Run V)).
   + unfold evenWidth. cbn [evenKind]. replace (p+q+3) with (S (S (S (p+q)))) by lia. reflexivity.
   + rewrite E. exact (D_window _ _ _ _ S0 G H M).
 - assert (S0:scales4 q (S p)) by (unfold scales4;lia).
   destruct (occupied_B q p D B (ls l (btoks Bs)) S0 (conj G H) A) as (a & [E _] & V).
   refine (send_back false (finalSize q (S p)) _ _ _ _ _ _ a _ _ V).
   + unfold evenWidth. cbn [evenKind]. replace (p+q+1) with (S (p+q)) by lia. reflexivity.
   + rewrite E. exact (B_window _ _ _ _ S0 G H M).
 - assert (S0:scales5 q (S p)).
   { split;[unfold scales4;lia|]. pose proof (compare_p4 (5+S p) q ltac:(lia)) as Y.
     rewrite p4plus in Y. change (p4 5) with 1024%Z in Y. exact Y. }
   destruct (occupied_V q p D B (ls l (btoks Bs)) S0 (conj G H) A) as (a & J & E & V).
   assert (F:Fin (WOv (final5 (S p+q)) *> 0inf)).
   { apply Fin_app. exists (@nil run);reflexivity. }
   destruct F as (R & F).
   assert (Y:suffix (evenKind FrozenV) (evenWidth FrozenV p q)=den R 0inf).
   { rewrite <-F. change (final5 (S p+q)) with (S (S (S (p+q)))). rewrite WOv_fzB by lia.
     unfold evenWidth. replace (p+q+1) with (S (p+q)) by lia. reflexivity. }
   exists R,R,(@nil N),a,(N.to_nat (a-2)). split;[exact Y|]. split;[constructor|].
   split;[exact J|]. split.
   + apply (proj2 (pay_window p q a ltac:(rewrite E;exact (V_window _ _ _ _ S0 G H M)))).
   + split;[unfold Walk; rewrite <-F; exact V|reflexivity].
Qed.
End Far.
End lin3e631_table.

Module lin3e631_drive.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e299_loose lin3e306_contact lin3e306_descend lin3e41_tow lin3e525_relay
 lin3e526_path lin3e537_drive lin3e539_limit lin3e539_unwind lin3e540_touch lin3r_round lin3e525_bridge lin3e631_table lin3e631_shape lin3e626_kind
 lin3e610_shift lin3e9_ret lin3e13_turn lin3e20_asc lin3e42_fast.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem occupied_return n Fb Q ds ss C x v c s p R :
 let k:=level n in let r:=atDate k Q in let q:=PEof C in
 roomAt n Q -> RegA C -> (0<=x /\ 4*x<=4^Z.of_nat C)%Z ->
 evenReady s p q -> suffix s p=den R 0inf ->
 drives (upperP k) ds ss r C x v ->
 freeAt n Fb R Q (zoneT ds ss [loose C v]) c ->
 exists T y dst, suffix (evenKind s) (evenWidth s p q)=den T 0inf /\
 payBand p q y /\ c -[tm]->+ dst /\
 freeAt n Fb T (S Q) (refill ds ss r (y+2)) dst.
Proof.
 intros k r q Room RC [L U] Size Eq D0 F.
 destruct (free_up _ _ _ _ _ _ F) as (a & m & Y0 & Data & A & B & ->).
 destruct (D0 a m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (point_bound C x (left_gap C v) RC L U (proj1 Band)) as Cap.
 destruct (even_table s p q _ _ (freeLeft n Fb Q) Bs Size Band Ready Cap)
   as (T & R0 & Us & b & y & Tail & Ge0 & J & Pay & Run & G).
 rewrite Eq in Run. unfold contact_at in E. fold q in E. rewrite <-E in Run.
 specialize (Gap (y+2) T (upperP k)).
 replace (y+2-2) with y in Gap by lia.
 rewrite <-G,<-lin3e9_ret.gapsR_app in Gap.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 assert (Big:ge2 (Us++Bs)) by (unfold ge2;apply Forall_app;exact (conj Ge0 Ge)).
 destruct (shift_room_word n Fb Q a m (Us++Bs) (repeat Tp (S (N.to_nat (b-2)))) _ T _
    Room Data Big eq_refl Gap) as (last & Path & Out).
 exists T,y,last. split;[exact Tail|]. split;[exact Pay|]. split;[|exact Out].
 refine (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run _)).
 unfold Walk. unfold lin3w_wipe.CHr in Path.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as Z0.
 rewrite app_nil_r in Z0. rewrite Z0 in Path.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Path.
Qed.
End Far.
End lin3e631_drive.
