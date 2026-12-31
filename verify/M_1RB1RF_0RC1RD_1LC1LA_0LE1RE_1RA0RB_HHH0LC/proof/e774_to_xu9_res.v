(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import one_fall b2_to_s3_walk c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval e19_to_e29_pass
 e22_aend_to_aend e225_to_e226_exit e35_to_e702_origin e37_to_e127_toti e772_bounds_to_bounds e774_to_e775_base e9_to_e16_pi r2_to_r6_sym
 r_to_t_count.
From L3 Require lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_clock.
Import lin3e774_residue.
Local Open Scope Z_scope.
(* At each step the remaining height decreases, while the difference
   from the threshold is multiplied by four. *)
Definition clock p x (t n:nat) T :=
 (t+n=p)%nat /\ scale t<=8*scale n-15*T /\
 15*T-8*scale n=scale t*(15*x-8*scale p).
(* The low digits of x keep it, and every price that follows from it, away from zero. The last ones, 4 modulo 8, exclude the price 0 itself.
   Adding whole registers changes nothing. *)
Definition digits p h x :=
 (3*h+4<=p)%nat /\
 exists d z, x=d+z*scale (S (S h)) /\ d mod 8=4 /\ marginSize p<d /\
 d+marginSize p<scale (S (S h)) /\ marginSize p<scale h.
Lemma first_clock p x : 15*x<8*scale p -> clock p x 0 p x.
Proof. intro H. unfold clock. change (scale 0) with 1. repeat split;lia. Qed.
Lemma next_clock p x t n T : clock p x t (S n) T ->
 clock p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros (P & D & E). unfold clock. rewrite (scaleS n) in D,E |- *.
 rewrite (scaleS t). repeat split;lia.
Qed.
(* After the first step the correction is a geometric sum with
   ratio sixteen. This also describes the low digits of the price. *)
Lemma clock_stage p x t n T : (t+n=p)%nat ->
 15*T-8*scale n=scale t*(15*x-8*scale p) ->
 if Nat.eqb t 0 then T=x else
 exists m,1<=m /\ T+scale (S (S n))*m=scale t*x+2*scale (S n).
Proof.
 intros <- E. destruct t as [|t].
 - change (scale 0) with 1 in E. cbn [Nat.add] in E. cbn. lia.
 - pose proof (lin3r14_win.inv15_ok t) as G. unfold lin3r14_win.pw in G. fold (scale t) in G.
   exists (1-8*lin3r14_win.inv15 t). split.
   + pose proof (scale_pos t). nia.
   + rewrite scale_add in E. repeat rewrite scaleS in E. repeat rewrite scaleS.
     pose proof (f_equal (Z.mul (scale n)) G) as F. nia.
Qed.
Lemma clock_left p h x t n T : digits p h x -> clock p x t n T -> 0<=T ->
 (t<=n+1 /\ h+1<n)%nat.
Proof.
 intros [P _] [J [D _]] B.
 assert (K:(t<=n+1)%nat).
 { destruct (Nat.le_gt_cases t (n+1)) as [I|I];[assumption|].
   assert (H:scale (S (S n))<=scale t) by (unfold scale;apply Z.pow_le_mono_r;lia).
   rewrite !scaleS in H. pose proof (scale_pos n). lia. }
 lia.
Qed.
Lemma clear_of_zero p h x t n T : digits p h x -> clock p x t n T ->
 (h<=n)%nat -> T< -marginSize p \/ marginSize p<T.
Proof.
 intros (P & d & z & E & D4 & D & B & R) C N.
 destruct C as (J & F & Eq). pose proof (clock_stage _ _ _ _ _ J Eq) as M.
 assert (L:0<marginSize p) by (unfold marginSize;lia).
 assert (G:exists b,T=scale t*x+b*scale (S n)).
 { destruct t.
   - exists 0. change (scale 0) with 1. change (T=x) in M. lia.
   - destruct M as (m & _ & U). exists (2-4*m). rewrite (scaleS (S n)) in U. nia. }
 destruct G as [b G].
 destruct (Nat.lt_ge_cases t h) as [I|I].
 - destruct (scale_div (t+S (S h)) (S n) ltac:(lia)) as [v V].
   rewrite scale_add in V.
   assert (A:T=scale t*(d+(z+b*v)*scale (S (S h)))) by (rewrite G,E,V;ring).
   pose proof (scale_pos t) as Q. pose proof (scale_pos (S (S h))) as U. set (y:=z+b*v) in *.
   assert (O:d+y*scale (S (S h))< -marginSize p \/ marginSize p<d+y*scale (S (S h))).
   { destruct (Z_le_gt_dec y (-1)) as [Y|Y];[left|right];clear - B D Y U;nia. }
   rewrite A. clear - O Q L. destruct O as [O|O];[left|right];nia.
 - assert (X8:x mod 8=4) by (rewrite E,!scaleS;replace (d+z*(4*(4*scale h))) with (d+(2*z*scale h)*8) by ring;rewrite Z.mod_add by lia;exact D4).
   assert (T0:T<>0).
   { intros ->. destruct (Nat.le_gt_cases t n) as [Q|Q].
     - destruct (scale_div t n Q) as [w U]. assert (V:15*x-8*scale p+8*w=0) by (apply (Z.mul_reg_l _ _ (scale t));[pose proof (scale_pos t);lia|rewrite U in Eq;lia]). clear - V X8. lia.
     - destruct (scale_div (S n) t Q) as [w U]. rewrite scaleS in U.
       assert (V:4*(w*(15*x-8*scale p))+8=0) by (apply (Z.mul_reg_l _ _ (scale n));[pose proof (scale_pos n);lia|rewrite U in Eq;lia]).
       pose proof (Z.div_mod x 4 ltac:(lia)) as X. replace (x mod 4) with 0 in X by (clear - X8;lia). rewrite X in V.
       replace (w*(15*(4*(x/4)+0)-8*scale p)) with (4*(w*(15*(x/4)-2*scale p))) in V by ring. clear - V. lia. }
   destruct (scale_div h t I) as [a A]. destruct (scale_div h (S n) ltac:(lia)) as [v V].
   assert (O:T=(a*x+b*v)*scale h) by (rewrite G,A,V;ring). set (y:=a*x+b*v) in *.
   destruct (Z.lt_trichotomy y 0) as [Y|[Y|Y]];[left|destruct T0;rewrite O,Y;reflexivity|right];clear - O R L Y;nia.
Qed.
Lemma digits_4 p h x : digits p h x -> x mod 4=0.
Proof. intros (_ & d & z & E & D & _). rewrite E,!scaleS. lia. Qed.
Lemma digits_shift p h x c r : digits p h x -> (h<r)%nat -> digits p h (x+c*scale (S r)).
Proof.
 intros (P & d & z & E & D) H. destruct (scale_div (S (S h)) (S r) ltac:(lia)) as [v V].
 split;[exact P|]. exists d,(z+c*v). split;[rewrite E,V;ring|exact D].
Qed.
Lemma clock_even p h x t n T : digits p h x -> clock p x t n T -> (2 | T).
Proof.
 intros D (J & _ & Eq). pose proof (clock_stage _ _ _ _ _ J Eq) as C. pose proof (digits_4 _ _ _ D) as X.
 destruct t as [|t]; [change (T=x) in C;exists (x/2);lia|].
 destruct C as (m & _ & C). exists (2*scale t*x+4*scale n*(1-2*m)). rewrite !scaleS in C. lia.
Qed.
End lin3e774_clock.

Module lin3e775_bill.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e15_psi lin3e17_law lin3e22_aend lin3e774_residue.
Local Open Scope N_scope. Local Open Scope Z_scope.
(* The modulus disappears from the final value. The remaining height
   and the price determine both the value and the token. *)
Definition shortE n T := 12-32*afterValue n T.
Definition shortToken n T := shortE n T+Z.of_N (qK (n-1))-T+2*Z.of_nat n+16.
(* It settles in the first c cells of its gap: they lower its value, and the token does not see them. *)
Definition bill q n T i m c :=
 let L:=(q+n+3)%nat in
 (i<LpN L)%N /\ Z.of_N c<=24*Z.of_nat L /\ 3*Z.of_N i+Z.of_N m+5=shortToken n T /\
 psi (FE L tE) i+Z.of_N c=shortE n T-4*Z.of_nat L-4.
(* Two banks of q digits in the price cancel the head of the shorter register. *)
Lemma short_exit n q T : exitV n q (T+2*scale (S q))=shortE n T.
Proof.
 unfold exitV,shortE. pose proof (fall_price n (T+2*scale (S q))) as A. pose proof (fall_price n T) as B.
 replace (S (q+n)) with (n+S q)%nat by lia. fold (scale (n+S q)) (scale n) in *. rewrite scale_add. lia.
Qed.
End lin3e775_bill.

Module lin3e775_finish.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition post q n v i m g l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) (N.to_nat m)
  (enc (fst (phiFN (FE (q+n+3) tE) i))) (tc tE *> [S0]^^(N.to_nat g) *> rr).
End lin3e775_finish.

Module lin3e775_seed.
Import lin3e774_residue lin3e772_index.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition lowStart P x := 24*scale P-chargeAt P x.
End lin3e775_seed.

Module lin3e775_walk.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e9_inv lin3e17_ret lin3e20_asc
 lin3e775_bill lin3e775_finish.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition shortCost q n T :=
 let P:=(q+n+3)%nat in
 shortE n T-4*Z.of_nat P-8-psi (FE P tE) 0+Z.of_nat (cOv P).
Lemma short_walk q n T v i m c g Bs l R :
 bill q n T i m c -> 6<=v -> shortCost q n T<=Z.of_N g-4 ->
 (c<=g)%N /\ 5<=shortToken n T /\
 post q n v i m (g-c) (ls l (btoks Bs)) (den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (Z.to_N (shortToken n T))
 (sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R).
Proof.
 intros (I & _ & C & F) V Room.
 set (P:=(q+n+3)%nat) in *.
 assert (B:shortToken n T=Z.of_N (5+3*i+m)).
 { lia. }
 pose proof (used_psi (FE P tE) i i (or_introl eq_refl)
   ltac:(change (maxSN (FE P tE)) with (LpN P-1)%N;lia) ltac:(lia)) as U.
 rewrite N.sub_diag in U.
 assert (Eq:shortCost q n T+4=Z.of_N (usedFN (FE P tE) i i)+Z.of_nat (cOv P)+Z.of_N c).
 { unfold shortCost. fold P. lia. }
 split;[lia|]. split;[lia|]. rewrite B,N2Z.id. unfold post. fold P.
 replace (ls (ls l (btoks Bs)) [2%nat;Z.to_nat v]) with (ls l (btoks (Z.to_N v::Bs))).
 2:{ change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs).
     rewrite lin3w_wipe.ls_append. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) by lia. reflexivity. }
 refine (ovf_walk _ _ _ _ _ _ _ _ I _). lia.
Qed.
End lin3e775_walk.

Module lin3e776_enough.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e27_merge lin3e774_residue lin3e38_lvk lin3e271_full lin3e230_tight lin3e35_kap lin3e35_hcr lin3e38_sz.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
(* More than the largest cost of a short child. *)
Definition enoughSlot P g :=
 256*scale P*scale P+66*Z.of_nat P+120<=Z.of_N g.
Local Opaque OGc LpN.
Lemma enough_math X n l u b c :
 976<=n -> n<=l -> 4*X=3*l+1 ->
 4096*(X*X)-5000*X<=15*u -> 0<=b -> 0<=c ->
 256*X*X+66*n+120<=Z.of_N (Z.to_N
   (Z.of_N (Z.to_N ((128*X+1)*b+u))-4+4*c-(24*l-9*n-4)-(8*l-3*n-4))).
Proof.
 intros. pose proof (no_loss ((128*X+1)*b+u)).
 assert (G:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (J:700*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (256*X*X) with (256*(X*X)) by ring. lia.
Qed.
Lemma fee_enough P b c : RegSz P -> 0<=b -> 0<=c ->
 enoughSlot P (train_cost P b c).
Proof.
 intros R B C. pose proof (OG_R P R) as F. fold (scale P) in F.
 pose proof (pow4_L P) as E. fold (scale (S P)) in E. rewrite scaleS in E.
 pose proof (LpN_lin P). pose proof (proj1 R).
 unfold enoughSlot,train_cost,middleFee,gz. cbv zeta.
 rewrite (KR_R P R),(UK_R P R).
 pose proof (enough_math (scale P) (Z.of_nat P) (Z.of_N (LpN P)) (OGc (S P) (KR P)) b c ltac:(lia) ltac:(lia) E F B C) as Z. rewrite (KR_R P R) in Z. exact Z.
Qed.
End lin3e776_enough.

Module lin3e775_clock.
Import lin3e774_residue.
Local Open Scope N_scope. Local Open Scope Z_scope.
Fixpoint seek (n:nat) (T v:Z) : nat*Z*Z :=
 match n with
 | O => (O,T,v)
 | S u => if T <? 0 then (n,T,v)
          else seek u (4*T-2*scale n) (v+3*T)
 end.
End lin3e775_clock.

Module lin3e777_bill.
Import lin3r_rules lin3r_round lin3t_round lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e774_residue lin3e775_bill
 lin3e775_finish.
Local Open Scope N_scope. Local Open Scope Z_scope.
(* The register falls through the whole train: what stands behind it is the shorter child. *)
Theorem finish_fall q n T w G a v :
 Shorter n q true w G (T+2*scale (S q)) ->
 Z.of_nat a+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m c,bill q n T i m c /\ forall g l rr,(c<=g)%N ->
 cfgR (ls l [2%nat;Z.to_nat v]) a (reg true w)
    (tc t1 *> [S0]^^(N.to_nat G) *> train Long n (N.to_nat g) rr) -[tm]->* post q n v i m (g-c) l rr.
Proof.
 intros (W & c & K & L & Cb & V & Walk) B.
 destruct (Walk a) as (m & C & Path). rewrite short_exit in V.
 pose proof (proj1 (proj2 (okG_blk _ K))) as I. rewrite L in I.
 pose proof (idx3 _ (okG_fex _ K)) as J. pose proof (lin3e29_pass.psiE_G _ _ K L) as E. rewrite L in J.
 exists (idx W),(N.of_nat m),c. split.
 - unfold bill,shortToken. cbn [hdd] in C. split;[exact I|]. repeat split;lia.
 - intros g l rr M. unfold post. rewrite Nat2N.id. exact (Path g _ rr M).
Qed.
End lin3e777_bill.

Module lin3xu2_seed.
(* Numbers only.
   `apart P h x`: the seed 24X - A of the price x stays away from zero, by its low digits. No word is read.
   Shifting the seed preserves the clock equation. Strip j of the
   cascade is strip j-1 at a lowered price.
   `raise r j`: what j extra drops add to the seed: 2 4^(r+1) + 2 4^r + ... (j terms) = (8/3)(4^(r+1) - 4^(r+1-j)). *)
Import lin3e774_residue lin3e774_clock lin3e775_seed lin3e775_clock.
Local Open Scope Z_scope.
Definition apart P h x := digits P h (lowStart P x).

Fixpoint raise (r j:nat) : Z := match j with O => 0 | S i => 2*scale (S r)+raise (r-1) i end.
Lemma raise_closed j : forall r,(j<=S r)%nat -> 3*raise r j=8*(scale (S r)-scale (S r-j)).
Proof.
 induction j as [|j IH];intros r H;cbn [raise].
 - rewrite Nat.sub_0_r. ring.
 - destruct r as [|r].
   + assert (j=O) by lia. subst j. cbn [raise]. change (scale 1) with 4. change (scale (1-1)) with 1. reflexivity.
   + replace (S r-1)%nat with r by lia. specialize (IH r ltac:(lia)).
     replace (S (S r)-S j)%nat with (S r-j)%nat by lia. rewrite (scaleS (S r)). lia.
Qed.
Lemma raise_nonneg j : forall r,0<=raise r j.
Proof. induction j as [|j IH];intro r;cbn [raise];[lia|]. pose proof (IH (r-1)%nat). pose proof (scale_pos (S r)). lia. Qed.
Lemma raise_last j : forall r,(j<=r)%nat -> raise r (S j)=raise r j+2*scale (S (r-j)).
Proof.
 induction j as [|j IH];intros r H.
 - cbn [raise]. rewrite Nat.sub_0_r. ring.
 - change (raise r (S (S j))) with (2*scale (S r)+raise (r-1) (S j)). rewrite IH by lia. cbn [raise].
   replace (r-1-j)%nat with (r-S j)%nat by lia. ring.
Qed.

Lemma clock_shift p x t n T s : clock p x t n T -> 15*(x+s)<8*scale p -> clock p (x+s) t n (T+scale t*s).
Proof.
 intros (P & D & E) H. pose proof (scale_pos t) as Q.
 split;[exact P|]. split;nia.
Qed.
Lemma clock_slope p x t n T s : clock p x t n T -> (8*scale p<=15*(x+s) <-> 8*scale n<=15*(T+scale t*s)).
Proof. intros (_ & _ & E). pose proof (scale_pos t) as Q. split;intro H;nia. Qed.

Lemma seek_le n : forall T v,(fst (fst (seek n T v))<=n)%nat.
Proof. induction n as [|n IH];intros T v;cbn [seek];[cbn;lia|]. destruct (T <? 0);[cbn;lia|]. pose proof (IH (4*T-2*scale (S n)) (v+3*T)). lia. Qed.
End lin3xu2_seed.

Module lin3xu2_seek.
(* At the first negative price either drop to the next register
   or lower the head in place. Both operations preserve the label. *)
Import lin3e82_word lin3e35_cst lin3e774_residue lin3e775_drop lin3e774_clock.
Local Open Scope Z_scope.
Definition halted p h x r n T v :=
 let t:=(p-n)%nat in let q:=(r+t)%nat in
 (h<n<=p)%nat /\ clock p x t n T /\ T< -marginSize p /\ 6<=v /\ 6<=reserve q T /\
 aim (wFresh q) (Z.to_N (reserve q T))=T+scale (S q).
Lemma reserve_big p q T : (q<=2*p)%nat -> T< -marginSize p -> 6<=reserve q T.
Proof. intros H N0. pose proof (kapG_le 3 q). unfold reserve. unfold marginSize in N0. lia. Qed.
End lin3xu2_seek.
