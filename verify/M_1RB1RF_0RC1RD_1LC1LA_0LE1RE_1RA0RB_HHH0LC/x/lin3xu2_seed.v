(* lin3xu2_seed (part law, shape B of lin3exu Q41: THE CASCADE).  Numbers only.
   `windowed P h x`: the price's residue premise, once for all seeds: the digit form of 24X - A and the window test of A mod 4^(h+2).
   Every seed 24X - A + z 4^(h+2) then has the digit form and is `good` when nonnegative (window_seed).
   `track p x t n T`: lin3e774_clock.clock plus the exact value of T after t train markers (15T - 8 4^n = 4^t (15x - 8 4^p)); it is
   stable under a shift of the seed (track_shift), which is why strip j of the cascade is strip j-1 at a lowered price.
   `raise r j`: what j extra drops add to the seed: 2 4^(r+1) + 2 4^r + ... (j terms) = (8/3)(4^(r+1) - 4^(r+1-j)). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b1_jump lin3e28_merge lin3e772_res lin3e774_residue lin3e774_clock lin3e774_land lin3e774_third lin3e772_index lin3e35_hcr lin3e775_seed lin3e775_clock lin3e777_clock.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

Definition windowed P h x :=
 digits P h (lowStart P x) /\ mwin false P h h (Z.to_N (chargeAt P x mod scale (S (S h))))=true.
Definition reseed P h x s := exists z,s=lowStart P x+z*scale (S (S h)).
Theorem window_seed P h x s : windowed P h x -> reseed P h x s -> digits P h s /\ (0<=s -> good P h s).
Proof.
 intros [D W] [z E]. set (M:=scale (S (S h))) in *.
 pose proof (proj1 D) as Size.
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (D1:digits P h s).
 { destruct D as (_ & d & y & F & L & U & H). split;[exact Size|]. exists d,(y+z).
   split;[|exact (conj L (conj U H))]. fold M in F |- *. rewrite E,F. ring. }
 assert (F:s= -chargeAt P x+(24*v+z)*M) by (rewrite E;unfold lowStart;rewrite V;ring).
 split;[exact D1|]. intro X. split;[exact D1|]. split;[exact X|]. split.
 - exact (from_window P h _ _ W X (ex_intro _ _ F)).
 - apply (from_window P h (chargeAt P x) _ W);[pose proof (scale_pos (S (S P)));lia|].
   exists (24*v+z+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
Lemma reseed_start P h x : reseed P h x (lowStart P x).
Proof. exists 0. ring. Qed.
Lemma reseed_add P h x s c r : reseed P h x s -> (h<r)%nat -> reseed P h x (s+c*scale (S r)).
Proof.
 intros [z E] H. destruct (scale_div (S (S h)) (S r) ltac:(lia)) as [v V].
 exists (z+c*v). rewrite E,V. ring.
Qed.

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
Lemma raise_scale k j r : (j<=S r)%nat -> raise (r+k) j=scale k*raise r j.
Proof.
 intro H. pose proof (raise_closed j r H) as A. pose proof (raise_closed j (r+k) ltac:(lia)) as B.
 replace (S (r+k)) with (k+S r)%nat in B by lia. replace (k+S r-j)%nat with (k+(S r-j))%nat in B by lia.
 rewrite !scale_add in B. nia.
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

Definition track p x t n T := clock p x t n T /\ 15*T-8*scale n=scale t*(15*x-8*scale p).
Lemma track_first p x : 15*x<8*scale p -> track p x 0 p x.
Proof. intro H. split;[exact (first_clock p x H)|]. change (scale 0) with 1. ring. Qed.
Lemma track_next p x t n T : track p x t (S n) T -> track p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros [C E]. split;[exact (next_clock _ _ _ _ _ C)|].
 rewrite (scaleS t). rewrite (scaleS n) in E |- *. lia.
Qed.
Lemma track_below p x t n T : track p x t n T -> 15*x<8*scale p.
Proof. intros [[_ [D _]] E]. pose proof (scale_pos t). nia. Qed.
Lemma track_shift p x t n T s : track p x t n T -> 15*(x+s)<8*scale p -> track p (x+s) t n (T+scale t*s).
Proof.
 intros [[P [D R]] E] H. pose proof (scale_pos t) as Q.
 assert (F:15*(T+scale t*s)-8*scale n=scale t*(15*(x+s)-8*scale p)) by lia.
 split;[|exact F]. split;[exact P|]. split;[nia|].
 destruct (Nat.eqb_spec t 0) as [Z|Z].
 - subst t. change (scale 0) with 1. lia.
 - destruct R as (m & M & V). exists m. split;[exact M|]. rewrite Z.mul_add_distr_l,<-Z.add_assoc,(Z.add_comm (scale t*s)),Z.add_assoc,V. ring.
Qed.
Lemma track_slope p x t n T s : track p x t n T -> (8*scale p<=15*(x+s) <-> 8*scale n<=15*(T+scale t*s)).
Proof. intros [_ E]. pose proof (scale_pos t) as Q. split;intro H;nia. Qed.

(* seek: the reached marker and value do not depend on the label, and shifting the start shifts the reached state *)
Lemma seek_label n : forall T v w,fst (seek n T v)=fst (seek n T w).
Proof. induction n as [|n IH];intros T v w;cbn [seek];[reflexivity|]. destruct (T <? 0);[reflexivity|apply IH]. Qed.
Lemma seek_le n : forall T v,(fst (fst (seek n T v))<=n)%nat.
Proof. induction n as [|n IH];intros T v;cbn [seek];[cbn;lia|]. destruct (T <? 0);[cbn;lia|]. pose proof (IH (4*T-2*scale (S n)) (v+3*T)). lia. Qed.
Lemma seek_shift d : 0<=d -> forall n T v w,
 let '(u,Y,_):=seek n T v in fst (seek n (T+d*1) w)=fst (seek u (Y+scale (n-u)*d) w).
Proof.
 intro D0. intros n T v w. rewrite Z.mul_1_r. revert d D0 T v w.
 induction n as [|n IH];intros d D0 T v w.
 - cbn [seek]. change (scale (0-0)) with 1. rewrite Z.mul_1_l. reflexivity.
 - cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|Pos].
   + rewrite Nat.sub_diag. change (scale 0) with 1. rewrite Z.mul_1_l. reflexivity.
   + rewrite (proj2 (Z.ltb_ge (T+d) 0)) by lia.
     specialize (IH (4*d) ltac:(lia) (4*T-2*scale (S n)) (v+3*T) w).
     pose proof (seek_le n (4*T-2*scale (S n)) (v+3*T)) as Le.
     destruct (seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] v'] eqn:W. cbn [fst] in Le.
     replace (4*(T+d)-2*scale (S n)) with (4*T-2*scale (S n)+4*d) by ring.
     rewrite (seek_label n _ (w+3*(T+d)) w),IH.
     replace (S n-u)%nat with (S (n-u)) by lia. rewrite scaleS. do 2 f_equal. ring.
Qed.
