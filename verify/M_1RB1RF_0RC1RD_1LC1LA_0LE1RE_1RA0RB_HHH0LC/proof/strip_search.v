(* A shorter child: the remaining price is multiplied by four at each marker, and the first negative one stops it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require fall_early price_charge_at price_register register_jump row_gaps size_costs size_level strip_head train_value_window
 word_value.
From L3 Require Import child_enter row_visit size_regular.
Import strip_head register_jump price_register word_value(Ew, edg) fall_early price_charge_at row_gaps row_visit row_constants row_ascent
 child_enter size_level size_costs.
Local Open Scope Z_scope.
(* At each step the remaining height decreases, while the difference
   from the threshold is multiplied by four. *)
Definition clock p x (t n:nat) T :=
 (t+n=p)%nat /\ p4 t<=8*p4 n-15*T /\
 15*T-8*p4 n=p4 t*(15*x-8*p4 p).
(* The last h+2 digits of a seed x are settled: no number with the same last digits comes near 0. A negative one is far below 0, by more than the room
   -marginSize p that a fresh register needs, and a positive one keeps its margin as well. x is 4 modulo 8, for the price is odd.
   Adding whole registers changes nothing. *)
Definition lowDigits p h x :=
 (forall k,let v:=x+k*p4 (S (S h)) in v<= -(24*Z.of_nat p+56) \/ 36<v) /\ x mod 8=4 /\ marginSize p<p4 h.
Definition digits p h x := (3*h+4<=p)%nat /\ lowDigits p h x.
(* They may be read from a multiple m*x: modulo the same power it is a number W, more than 36 m, with room for m margins above. *)
Lemma digits_of p h x m W : 0<m -> (p4 (S (S h)) | m*x-W) -> 36*m<W -> W+m*(24*Z.of_nat p+56)<=p4 (S (S h)) ->
 x mod 8=4 -> marginSize p<p4 h -> lowDigits p h x.
Proof.
 intros M (c & C) Lo Hi E8 R. split;[|exact (conj E8 R)]. intros k v. assert (F:m*v=W+(c+m*k)*p4 (S (S h))) by (unfold v;lia). clearbody v.
 destruct (Z_le_gt_dec (c+m*k) (-1));[left|right];nia.
Qed.
Lemma low_h p h x : lowDigits p h x -> (2<=h)%nat.
Proof.
 intros (_ & _ & M). destruct h as [|[|h]];[| |lia];exfalso;unfold marginSize in M;[change (p4 0) with 1 in M|change (p4 1) with 4 in M];lia.
Qed.
Definition digits_h p h x (D:digits p h x) := low_h p h x (proj2 D).
(* The seed of the price x. *)
Definition lowStart P x := 24*p4 P-chargeAt P x.
(* A fall through whole sizes takes a multiple of 4^(K+1) from the price for each: what is left at the size K has the digits of the seed. *)
Theorem fall_rest P K h r : RegSz P -> lowDigits P h (lowStart P r) -> (h<P)%nat -> (h<=K<=P)%nat ->
 let V:=price_register.tollL P-r-2*Z.of_N (LpN K)-4-r mod 4 in V<= -(6*Z.of_nat P+20) \/ 0<V.
Proof.
 intros Rg (Free & _) H3 HK V. pose proof (Z.mod_pos_bound r 4 ltac:(lia)) as R4.
 destruct (landing_residue.LpN_diff K (P-K)) as [q Q]. replace (K+(P-K))%nat with P in Q by lia.
 destruct (p4_div (S h) (S K) ltac:(lia)) as [m M]. destruct (p4_div (S h) P ltac:(lia)) as [n N]. rewrite M in Q.
 pose proof (UK_R P Rg) as U. pose proof (L_A P) as L.
 assert (F:4*V+24+4*(r mod 4)=lowStart P r+(2*n+2*q*m)*p4 (S (S h))) by (unfold V,lowStart,chargeAt in *;rewrite (fourS (S h));lia). clearbody V.
 destruct (Free (2*n+2*q*m));lia.
Qed.
Lemma clock_below p x t n T : (t+n=p)%nat -> 15*x<8*p4 p -> 15*T-8*p4 n=p4 t*(15*x-8*p4 p) -> clock p x t n T.
Proof. intros P H E. split;[exact P|]. split;[|exact E]. pose proof (four_pos t). nia. Qed.
Lemma next_clock p x t n T : clock p x t (S n) T ->
 clock p x (S t) n (4*T-2*p4 (S n)).
Proof.
 intros (P & D & E). unfold clock. rewrite (fourS n) in D,E |- *.
 rewrite (fourS t). repeat split;lia.
Qed.
(* The corrections of the t steps are a geometric sum with ratio sixteen. This also describes the low digits of the price. *)
Lemma clock_sum p x t n T : clock p x t n T -> T=p4 t*x+2*p4 (S n)*train_value_window.inv15 t.
Proof.
 intros (<- & _ & E). pose proof (train_value_window.inv15_ok t) as G.
 rewrite p4plus in E. rewrite fourS. apply (f_equal (Z.mul (p4 n))) in G. lia.
Qed.
Lemma clock_left p h x t n T : digits p h x -> clock p x t n T -> 0<=T ->
 (t<=n+1 /\ h+1<n)%nat.
Proof.
 intros [P _] [J [D _]] B.
 assert (K:(t<=n+1)%nat).
 { destruct (Nat.le_gt_cases t (n+1)) as [I|I];[assumption|].
   assert (H:p4 (S (S n))<=p4 t) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
   rewrite !fourS in H. pose proof (four_pos n). lia. }
 lia.
Qed.
Lemma clear_of_zero p h x t n T : digits p h x -> clock p x t n T ->
 (h<=n)%nat -> T< -marginSize p \/ 0<T.
Proof.
 intros (P & Free & X8 & R) C N.
 pose proof (clock_sum _ _ _ _ _ C) as G0. destruct C as (J & F & Eq).
 assert (L:0<marginSize p) by (unfold marginSize;lia).
 set (b:=2*train_value_window.inv15 t). assert (G:T=p4 t*x+b*p4 (S n)) by (unfold b;lia). clearbody b. clear G0.
 destruct (Nat.lt_ge_cases t h) as [I|I].
 - destruct (p4_div (t+S (S h)) (S n) ltac:(lia)) as [v V].
   rewrite p4plus in V.
   assert (A:T=p4 t*(x+b*v*p4 (S (S h)))) by (rewrite G,V;ring).
   pose proof (four_pos t) as Q. rewrite A. destruct (Free (b*v)) as [O|O];[left|right];clear - O Q;unfold marginSize;nia.
 - assert (T0:T<>0).
   { intros ->. destruct (Nat.le_gt_cases t n) as [Q|Q].
     - destruct (p4_div t n Q) as [w U]. assert (V:15*x-8*p4 p+8*w=0) by (apply (Z.mul_reg_l _ _ (p4 t));[pose proof (four_pos t);lia|rewrite U in Eq;lia]). clear - V X8. lia.
     - destruct (p4_div (S n) t Q) as [w U]. rewrite fourS in U.
       assert (V:4*(w*(15*x-8*p4 p))+8=0) by (apply (Z.mul_reg_l _ _ (p4 n));[pose proof (four_pos n);lia|rewrite U in Eq;lia]).
       pose proof (Z.div_mod x 4 ltac:(lia)) as X. replace (x mod 4) with 0 in X by (clear - X8;lia). rewrite X in V.
       replace (w*(15*(4*(x/4)+0)-8*p4 p)) with (4*(w*(15*(x/4)-2*p4 p))) in V by ring. clear - V. lia. }
   destruct (p4_div h t I) as [a A]. destruct (p4_div h (S n) ltac:(lia)) as [v V].
   assert (O:T=(a*x+b*v)*p4 h) by (rewrite G,A,V;ring). set (y:=a*x+b*v) in *.
   destruct (Z.lt_trichotomy y 0) as [Y|[Y|Y]];[left|destruct T0;rewrite O,Y;reflexivity|right];clear - O R L Y;nia.
Qed.
Lemma digits_shift p h x c r : digits p h x -> (h<r)%nat -> digits p h (x+c*p4 (S r)).
Proof.
 intros (P & Free & X8 & R) H. destruct (p4_div (S (S h)) (S r) ltac:(lia)) as [v V]. destruct (p4_div 2 (S r) ltac:(lia)) as [w W].
 split;[exact P|]. split;[|split;[|exact R]].
 - intro k. replace (x+c*p4 (S r)+k*p4 (S (S h))) with (x+(c*v+k)*p4 (S (S h))) by (rewrite V;ring). apply Free.
 - rewrite W. change (p4 2) with 16. clear - X8. lia.
Qed.
Lemma clock_four p h x t n T : digits p h x -> clock p x t n T -> T mod 4=0.
Proof.
 intros D C. rewrite (clock_sum _ _ _ _ _ C),fourS. assert (X:x mod 4=0) by (destruct D as (_ & _ & X8 & _);lia).
 replace (p4 t*x+_) with ((p4 t*(x/4)+2*p4 n*train_value_window.inv15 t)*4) by (rewrite (Z.div_mod x 4) at 2 by lia;rewrite X;ring). apply Z.mod_mul. lia.
Qed.
(* The modulus disappears from the final value. The remaining height
   and the price determine both the value and the token. *)
Definition shortE n T := 12-32*afterValue n T.
Definition shortToken n T := shortE n T+Z.of_nat (register_cells.trainMass n)-T-4*Z.of_nat n+10.
(* Two banks of q digits in the price cancel the head of the shorter register. *)
Lemma short_exit n q T : exitV n q (T+2*p4 (S q))=shortE n T.
Proof.
 unfold exitV,shortE. pose proof (fall_price n (T+2*p4 (S q))) as A. pose proof (fall_price n T) as B.
 replace (S (q+n)) with (n+S q)%nat by lia. rewrite p4plus. lia.
Qed.
Definition shortCost q n T := shortE n T+spill (q+n+3)-4.
(* Numbers only.
   `raise r j`: what j extra drops add to the seed: 2 4^(r+1) + 2 4^r + ... (j terms) = (8/3)(4^(r+1) - 4^(r+1-j)). *)
Fixpoint raise (r j:nat) : Z := match j with O => 0 | S i => 2*p4 (S r)+raise (r-1) i end.
Lemma raise_closed j : forall r,(j<=S r)%nat -> 3*raise r j=8*(p4 (S r)-p4 (S r-j)).
Proof.
 induction j as [|j IH];intros r H;cbn [raise].
 - rewrite Nat.sub_0_r. ring.
 - destruct r as [|r].
   + assert (j=O) by lia. subst j. cbn [raise]. change (p4 1) with 4. change (p4 (1-1)) with 1. reflexivity.
   + replace (S r-1)%nat with r by lia. specialize (IH r ltac:(lia)).
     replace (S (S r)-S j)%nat with (S r-j)%nat by lia. rewrite (fourS (S r)). lia.
Qed.
Lemma raise_nonneg j : forall r,0<=raise r j.
Proof. induction j as [|j IH];intro r;cbn [raise];[lia|]. pose proof (IH (r-1)%nat). pose proof (four_pos (S r)). lia. Qed.
Lemma raise_last j : forall r,raise r (S j)=raise r j+2*p4 (S (r-j)).
Proof.
 induction j as [|j IH];intro r.
 - cbn [raise]. rewrite Nat.sub_0_r. ring.
 - change (raise r (S (S j))) with (2*p4 (S r)+raise (r-1) (S j)). rewrite IH. cbn [raise].
   replace (r-1-j)%nat with (r-S j)%nat by lia. ring.
Qed.

(* At the first negative price either drop to the next register
   or lower the head in place. Both operations preserve the label. *)
(* No marker is absorbed yet (n = p), or the value is within one step below zero. *)
Definition halted p h x r n T :=
 let t:=(p-n)%nat in let q:=(r+t)%nat in
 (h<n<=p)%nat /\ clock p x t n T /\ T< -marginSize p /\ 6<=priceOf q T /\
 (n=p \/ -2*p4 (S n)<=T) /\ T mod 4=0.
Lemma reserve_big p q T : (q<=2*p)%nat -> T< -marginSize p -> 6<=priceOf q T.
Proof. intros H N0. pose proof (kapG_le 3 q). rewrite priceOf_gen. unfold marginSize in N0. lia. Qed.
