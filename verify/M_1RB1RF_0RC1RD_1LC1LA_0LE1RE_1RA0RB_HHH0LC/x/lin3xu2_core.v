(* lin3xu2_core (part law, shape B of lin3exu Q41): THE CASCADE AS ONE VISIT PART, strip index j a variable.
   A climber of size P with price x meets a Dd slot.  X = 4^P, A = chargeAt P x, w = 15A/X.
   Strip j (`onStrip`, edges in `strip_edges`):  (512 - 160/4^j) X < 15A <= (512 - 40/4^j) X, i.e. 352..472 (j = 0, lin3xt9_core.visitA), 472..502, 502..509.5, 509.5..511.375, ... -> 512.
   The visit leaves j + 1 markers, the token and the word WOv(2P+3-j); marker index n and value T are those of lin3e775_law.priceSeek at the
   lowered price x_j = x - (raise P j)/4 = x - (8X/3)(1 - 4^-j) (`cascade_price`, `lowered_seed`), and the token too (`token_down`).
   Two entries: `visitB` from the contact inside the slot (lin3xt9_core.ddSlot; needs 4x <= KR, w <= about 480) and
   `visitH` from the contact behind the surviving six-gap marker (`highSlot`; w > about 480), where the first two labels change places.
   No route, no level; the residue enters only through `windowed` (lin3xu2_seed), which implies lin3xt9_core.seeds. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3xt9_core lin3exk_contact lin3e775_law lin3e525_tick lin3e767_cross.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e772_index lin3e774_residue lin3e774_clock lin3e774_land lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_seek lin3xu2_fall.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

(* ---- numbers ---- *)
Definition onStrip P j x := 15*(lowStart P x+raise P j)<8*scale P /\ 8*scale P<=15*(lowStart P x+raise P (S j)).
Theorem strip_edges P j x : (j<=P)%nat ->
 onStrip P j x <-> (512*scale j-160)*scale P<15*chargeAt P x*scale j<=(512*scale j-40)*scale P.
Proof.
 intro J. unfold onStrip,lowStart.
 pose proof (raise_closed j P ltac:(lia)) as A. pose proof (raise_closed (S j) P ltac:(lia)) as B.
 pose proof (scale_pos j) as Q. replace (S P-S j)%nat with (P-j)%nat in B by lia. replace (S P-j)%nat with (S (P-j)) in A by lia.
 rewrite !scaleS in *. pose proof (scale_add j (P-j)) as E. replace (j+(P-j))%nat with P in E by lia.
 set (u:=scale (P-j)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *. set (y:=scale j) in *.
 assert (F1:(512*y-160)*X=(512*X-160*u)*y) by (rewrite E;ring).
 assert (F2:(512*y-40)*X=(512*X-40*u)*y) by (rewrite E;ring).
 rewrite F1,F2,<-(Z.mul_lt_mono_pos_r y),<-(Z.mul_le_mono_pos_r _ _ y) by exact Q. split;intros [H1 H2];split;lia.
Qed.
Lemma strip_zero P x : (1<=P)%nat -> onStrip P 0 x <-> lin3xt9_core.bandA P x.
Proof.
 intro H. unfold onStrip,lin3xt9_core.bandA,overPrice,lin3e777_child.switchBand. cbn [raise]. unfold lowStart.
 rewrite scaleS. split;intros [A B];split;lia.
Qed.
Definition lowered P j x := x-raise P j/4.
Theorem lowered_seed P j x : lowStart P (lowered P j x)=lowStart P x+raise P j.
Proof.
 assert (E:exists c,raise P j=4*c).
 { generalize P. induction j as [|j IH];intro p;cbn [raise];[exists 0;reflexivity|].
   destruct (IH (p-1)%nat) as [c C]. exists (2*scale p+c). rewrite C,scaleS. ring. }
 destruct E as [c C]. unfold lowered,lowStart,chargeAt. rewrite C,(Z.mul_comm 4 c),Z.div_mul by lia. ring.
Qed.
Lemma windowed_seeds P h x : windowed P h x -> lin3xt9_core.seeds P h x.
Proof.
 intro W. destruct (proj1 W) as [Size _]. destruct (scale_div (S (S h)) P ltac:(lia)) as [v V].
 assert (F:forall c,lin3xt9_core.seedOK P h x c).
 { intro c. unfold lin3xt9_core.seedOK. apply (window_seed P h x _ W). exists ((c-24)*v). unfold lowStart. rewrite V. ring. }
 exact (conj (F 24) (conj (F 28) (F 32))).
Qed.
Theorem token_down q n T : (2<=q+n)%nat -> shortToken q n T=shortToken (S q) n T.
Proof.
 intro H. unfold shortToken,shortE,evenValue,afterValue. change (Z.of_nat (hdd true)) with 0.
 replace (S q+n-2)%nat with (S (q+n-2)) by lia. rewrite !scaleS.
 assert (E:scale n*scale q=16*scale (q+n-2)).
 { change 16 with (scale 2). rewrite <-!scale_add. f_equal. lia. }
 set (w:=scale (q+n-2)) in *. set (c:=6*Z.of_N (LpN n)-6).
 replace (scale n*(T+4*(4*scale q)+6*Z.of_N (LpN n)-6)) with (scale n*(T+c)+16*(scale n*scale q)) by (unfold c;ring).
 replace (scale n*(T+4*scale q+6*Z.of_N (LpN n)-6)) with (scale n*(T+c)+4*(scale n*scale q)) by (unfold c;ring).
 rewrite E. lia.
Qed.
Theorem token_strip P n T j : (n<=P)%nat -> (j<=P)%nat -> (2<=P)%nat -> shortToken (P-j+(P-n)) n T=shortToken (P+(P-n)) n T.
Proof.
 intros N J P2. induction j as [|j IH];[rewrite Nat.sub_0_r;reflexivity|].
 rewrite <-IH by lia. rewrite token_down by lia. f_equal. lia.
Qed.

(* ---- the fall, from the two entries ---- *)
Definition cascade P j x := let '(n,T,v):=priceSeek P x in later j (P+(P-n)) n T v.
Definition cascadeH P i x := let '(n,T,v):=seek P (lowStart P x+2*scale (S P)) (KR P-3*x+6) in later i (P-1+(P-n)) n T v.
Definition sixLabel P := 6*Z.of_N (LpN P)+2.
Definition fallsTo P j x ws q n T v :=
 length ws=j /\ Forall (fun m=>6<=m) ws /\ 6<=v /\ (1<=n<=P)%nat /\ (q+n=P+P-j)%nat /\ T< -marginSize P /\ (n,T)=fst (priceSeek P (lowered P j x)).
Lemma price_label P x v : fst (priceSeek P x)=fst (seek P (lowStart P x) v).
Proof. unfold priceSeek. apply seek_label. Qed.

Lemma cascade_run P h x j a b G :
 (2<=h)%nat -> windowed P h x -> (h+j<P)%nat -> 15*(lowStart P x+raise P j)<8*scale P ->
 lowAim P a G=lowStart P x -> label a b=KR P-3*x+6 -> (a<=LpN (S P))%N -> (0<=lowStart P x -> (2<=a)%N) -> (6<=G)%N ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 halted P h (lowStart P x+raise P j) (P-j) n T v /\ q=(P-j+(P-n))%nat /\ fallsTo P j x ws q n T v /\
 forall l rr,pos P a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top E U B I G6. pose proof (raise_nonneg j P) as Rn.
 destruct (window_seed P h x _ W (reseed_start P h x)) as [D Good]. pose proof (proj1 D) as Size.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a G)) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a G<scale (S (S P))) by (rewrite E,!scaleS;pose proof (scale_pos P);lia).
 pose proof (seek_low P h _ P D Good ltac:(lia) P O P a b G Tr ltac:(lia) ltac:(lia) Cap B G6 ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F. unfold cascade.
 pose proof (price_label P x (KR P-3*x+6)) as PL0.
 pose proof (seek_stop P (lowStart P x) (KR P-3*x+6)) as Stp. unfold priceSeek in *.
 pose proof (seek_shift (raise P j) Rn P (lowStart P x) (KR P-3*x+6) 0) as Sh.
 destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St Run].
 assert (N0:(n0<=P)%nat) by (unfold halted in St;lia).
 pose proof (later_run P h H2 j P (lowStart P x) n0 T0 v0 (windowed_all P h x _ W (reseed_start P h x)) ltac:(lia) St Top) as L.
 pose proof (later_closed j (P+(P-n0)) n0 T0 v0 ltac:(lia) Stp) as C.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[exact Len|]. split;[exact All|]. split;[tauto|]. split;[lia|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite Sh,(raise_scale (P-n0) j P) by lia. reflexivity.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.
(* the high entry: the register of size P that stands behind the surviving six-gap marker, price x *)
(* the register stands in its UPPER half here (a is near 2 LpN P), so only the value below zero is asked, not the lower head digit *)
Definition highSlot P x a b G := (6<=G)%N /\ (a<=2*LpN P)%N /\ lowStart P x+2*scale (S P)<0 /\
 lowAim (P-1) a G=lowStart P x+2*scale (S P) /\ label a b=KR P-3*x+6.
Lemma seek_neg n T v : T<0 -> seek n T v=(n,T,v).
Proof. intro H. destruct n as [|n];cbn [seek];[reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.
Lemma cascadeH_run P h x i a b G :
 (2<=h)%nat -> windowed P h x -> (h+S i<P)%nat -> 15*(lowStart P x+raise P (S i))<8*scale P -> highSlot P x a b G ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ q=(P-S i+(P-n))%nat /\ fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top (G6 & Ha & Ng & E & U). cbn [raise] in Top. pose proof (raise_nonneg i (P-1)) as Rn.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 destruct (window_seed P h x _ W Rs) as [D Good]. pose proof (proj1 D) as Size.
 pose proof (scale_pos P) as X0.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ D (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Run:forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt (P-1+(P-P)) P s (KR P-3*x+6) l rr).
 { intros l rr. replace (P-1+(P-P))%nat with (P-1)%nat by lia. rewrite <-U,<-E.
   exact (low_descent (P-1) a b G P ltac:(lia) ltac:(replace (S (P-1)) with P by lia;exact Ha) G6 ltac:(rewrite E;lia) l rr). }
 unfold cascadeH. fold s.
 pose proof (seek_stop P s (KR P-3*x+6)) as Stp.
 pose proof (seek_shift (raise (P-1) i) Rn P s (KR P-3*x+6) 0) as Sh.
 rewrite (seek_neg P s _ Ng) in *.
 pose proof (later_run P h H2 i (P-1) s P s (KR P-3*x+6) (windowed_all P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia)) as L.
 pose proof (later_closed i (P-1+(P-P)) P s (KR P-3*x+6) ltac:(lia) Stp) as C.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 replace (s+raise (P-1) i) with (lowStart P x+raise P (S i)) in St2 by (unfold s;cbn [raise];ring).
 replace (P-1-i)%nat with (P-S i)%nat in * by lia.
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[cbn [length];lia|]. split;[constructor;[unfold sixLabel;pose proof (LpN_pos P);lia|exact All]|]. split;[tauto|]. split;[lia|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite (raise_scale (P-P) i (P-1)),<-Sh by lia. unfold s. cbn [raise]. do 2 f_equal. ring.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.

(* ---- the ends ---- *)
Lemma reseed_raise P h x i : forall r s,(h+i<=r)%nat -> reseed P h x s -> reseed P h x (s+raise r i).
Proof.
 induction i as [|i IH];intros r s H R;cbn [raise];[rewrite Z.add_0_r;exact R|].
 rewrite Z.add_assoc. apply IH;[lia|]. apply reseed_add;[exact R|lia].
Qed.
(* `start g l rr` reaches the shorter child whose bill is that of (q, n, T), behind the markers ws and v *)
Definition childOf (start:side -> side -> Q*tape) ws q n T v := exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N -> start l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g (ls l (btoks (leftOf ws))) rr.
Lemma strip_child P h x j q n T v :
 (2<=h)%nat -> (h+j<P)%nat -> windowed P h x -> 8*scale P<=15*(lowStart P x+raise P (S j)) ->
 halted P h (lowStart P x+raise P j) (P-j) n T v -> q=(P-j+(P-n))%nat -> shortEnd q n T v.
Proof.
 intros H2 J W Slope St Q. rewrite (raise_last j P),Z.add_assoc in Slope by lia. subst q.
 exact (short_end P h _ (P-j) n T v H2 (windowed_all P h x _ W (reseed_raise P h x j P _ ltac:(lia) (reseed_start P h x))) ltac:(lia) St Slope).
Qed.
Theorem visitB P h x a b e j :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> windowed P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v.
Proof.
 intros Rg H2 J W [E0 C] [Top Slope]. pose proof (raise_nonneg j P) as Rn.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_run P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as R.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_child P h x j q n T v H2 J W Slope St Q) as (i & m & Cost & End).
 exists i,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.
Theorem visitH P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> windowed P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v.
Proof.
 intros H2 J W Slot [Top Slope].
 pose proof (cascadeH_run P h x i a b G H2 W J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_child P h x (S i) q n T v H2 J W Slope St Q) as (i0 & m & Cost & End).
 exists i0,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.

(* the other end: past the limit 512 X the register falls as a whole train of its own size.
   `fellAll`: the value after the last drop is below the cost of the whole train.  At i = 0 and x > 26/3 X (15A >= 520 X + 50) this is the lean law's tape. *)
Definition fellAll q T := T+8*Z.of_N (LpN q)+6<=0.
Definition placeTape q n T g R := trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) (runsA n (Some g) R)).
Theorem placeH P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> windowed P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 (fellAll q T -> forall l Bs g R,ge2 Bs ->
  pos (P-1) a b G P (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
  Walk l (Z.to_N v::leftOf ws++Bs) (N.of_nat (6*Lp q+2)) (placeTape q n T g R)).
Proof.
 intros H2 J W Slot Hi.
 assert (Top:15*(lowStart P x+raise P (S i))<8*scale P).
 { pose proof (raise_closed (S i) P ltac:(lia)) as A. pose proof (scale_pos (S P-S i)). rewrite scaleS in A. unfold lowStart. lia. }
 pose proof (cascadeH_run P h x i a b G H2 W J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct F as (_ & All & V6 & Hn & Sum & N0 & _). intros Fell l Bs g R HB.
 assert (HB2:ge2 (leftOf ws++Bs)).
 { apply Forall_app. split;[|exact HB]. unfold leftOf. apply Forall_rev,Forall_map. inversion All;subst.
   match goal with X:Forall _ ws |- _ => revert X end. apply Forall_impl. intros z Hz. lia. }
 eapply evstep_progress_trans;[apply Run|]. rewrite <-ls_app3,<-btoks_app.
 exact (place_end P q n T v l _ g R ltac:(lia) ltac:(lia) N0 Fell V6 HB2).
Qed.
Theorem lean_edge P x : (2<=P)%nat -> 520*scale P+50<=15*chargeAt P x -> fellAll (P-1) (lowStart P x+2*scale (S P)).
Proof.
 intros H A. unfold fellAll,lowStart. pose proof (LpN_Z (P-1)) as L. replace (S (P-1)) with P in L by lia. fold (scale P) in L. rewrite scaleS. lia.
Qed.
(* at any number of drops the register has either fallen as a whole train, or the price is in a window just below 15A = 512 X + 8 X/16^t
   (t = the number of markers absorbed so far, n = P - t left), of width at most 40 4^(q+1) against 8 4^n: relative width about 4^-i after i drops *)
Theorem fell_or_window P h x j q n T v : (j<=P)%nat ->
 halted P h (lowStart P x+raise P j) (P-j) n T v -> q=(P-j+(P-n))%nat -> ~fellAll q T ->
 8*scale n-40*scale (S q)<scale (P-n)*(15*chargeAt P x-512*scale P)<8*scale n+50.
Proof.
 intros J St Q Not. unfold halted in St. destruct St as (L & [_ E] & N0 & _).
 pose proof (raise_closed j P ltac:(lia)) as A.
 assert (Up:scale (P-n)*scale (S P-j)=scale (S q)) by (rewrite <-scale_add;f_equal;lia).
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. unfold fellAll in Not. unfold marginSize in N0.
 set (y:=scale (P-n)) in *. set (R:=raise P j) in *. set (u:=scale (S P-j)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *.
 rewrite scaleS in A. fold X in A. unfold lowStart in E. fold X c in E.
 assert (F:15*T-8*scale n=y*(512*X-15*c)-40*(y*u)).
 { rewrite E. replace (15*(24*X-c+R)-8*X) with (512*X-15*c-40*u) by lia. ring. }
 rewrite Up in F. lia.
Qed.
