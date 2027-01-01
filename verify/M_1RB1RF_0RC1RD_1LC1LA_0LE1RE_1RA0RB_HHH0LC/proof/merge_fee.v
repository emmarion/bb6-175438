(* The child that a merge starts, in a row or at the root: its value, its price, and the token that it sends back. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent child_lives machine_rules price_register register_cost register_state row_ascent size_costs train_left
 visit_landing trail_turn.
From L3 Require Import row_table row_visit size_regular size_row.
Import price_register child_behind_parent row_visit row_ascent register_state size_costs size_row row_table visit_landing machine_rules register_cost
 train_left.
Local Open Scope Z_scope.
(* What the price x and the gap g leave for the child: its value. *)
Definition hitValue P x g := mergeValue P x+4-g.
Lemma child_scale P : let X:=p4 (2*S P+2) in FF (2*P+3)=4*X /\ p4 (S (Pnx P))=4*(X*X).
Proof.
 intro X. unfold X,FF. rewrite !p4_eq. replace (2*P+3+2)%nat with (S (2*S P+2)) by lia. replace (S (Pnx P)) with (S ((2*S P+2)+(2*S P+2))) by (unfold Pnx;lia).
 rewrite !Nat2Z.inj_succ,(Nat2Z.inj_add (2*S P+2) (2*S P+2)),!Z.pow_succ_r,Z.pow_add_r by lia. split;ring.
Qed.
Definition hitCost P b c :=
 (128*p4 P+1)*b+OGc P-4+4*c-KR P-price_register.tollL P.
Lemma train_price P b c : RegSz P -> 0<=b -> 0<=c -> Z.of_N (train_cost P b c)=hitCost P b c.
Proof.
 intros R B C. destruct (row_constants.costs_R P R) as (Kp & Up & A).
 assert (0<=(128*p4 P+1)*b) by (apply Z.mul_nonneg_nonneg;[pose proof (four_pos P);lia|exact B]).
 unfold train_cost,hold,middleFee,row_gaps.gz,hitCost. rewrite (Z2N.id ((128*p4 P+1)*b+_)) by lia. apply Z2N.id. lia.
Qed.
(* The same fee as a polynomial in X = 4^P. *)
Lemma fee_closed P b c : RegSz P -> let X:=p4 P in let n:=Z.of_nat P in
 15*hitCost P b c=4096*(X*X)+1920*(X*b)+5760*(n*X)+7200*X+225*n+15*b+60*c+374.
Proof.
 intros R X n. pose proof (row_constants.OG_exact P) as O. cbv zeta in O. pose proof (KR_R P R). pose proof (UK_R P R). pose proof (L_A P).
 unfold hitCost. fold X n in O,H,H0,H1 |- *. lia.
Qed.
Lemma hit_closed P b c d : RegSz P ->
 hitValue P d (hitCost P b c)=p4 P*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c.
Proof.
 intro H. unfold hitValue,mergeValue,PEof,hitCost.
 pose proof (OG_PE P). pose proof (size_costs.KR_R _ H). pose proof (size_costs.UK_R _ H). pose proof (register_size.L_A P). nia.
Qed.
(* A fee that was made at the prices b and c and is merged at the later price x keeps the child inside its law, by the size of x alone:
   where the charge of x is at most n/k scales, the value is below n/(8k) squares of the child's scale. *)
Theorem hit_range P b c x k n : RegSz P -> 0<=b<=x -> 0<=c -> b+4*c<=31*p4 P ->
 0<k -> k*(12*Z.of_nat P+16+4*x)<=n*p4 P -> let y:=hitValue P x (hitCost P b c) in
 3<=y /\ 8*k*y<n*p4 (2*S P+2).
Proof.
 intros R B C L K H y. unfold y. rewrite hit_closed by exact R. pose proof (A_big _ R).
 replace (2*S P+2)%nat with (P+P+4)%nat by lia. rewrite !p4plus. change (p4 4) with 256.
 set (A:=p4 P) in *. pose proof (Z.mul_nonneg_nonneg A (x-b) ltac:(lia) ltac:(lia)). pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) ltac:(lia)).
 split;[lia|].
 pose proof (Z.mul_le_mono_nonneg_l _ _ (256*A) ltac:(lia) H). pose proof (Z.mul_nonneg_nonneg (k*A) b ltac:(nia) ltac:(lia)). pose proof (Z.mul_pos_pos k A ltac:(lia) ltac:(lia)).
 pose proof (Z.mul_nonneg_nonneg (k*A) (Z.of_nat P) ltac:(lia) ltac:(lia)). pose proof (Z.mul_nonneg_nonneg k (15*Z.of_nat P+26+b+4*c) ltac:(lia) ltac:(lia)). lia.
Qed.
(* The price of the child, and the token that it sends back. *)
Definition bill P x g := childPrice (2*P+3) (hitValue P x (Z.of_N g)).
Definition token P x g := childToken (2*P+3) ((128*p4 P+1)*x+OGc P+2) (hitValue P x (Z.of_N g)).
Lemma price_floor P y : RegA P -> 2*y<=5*p4 (2*S P+2) -> 51*p4 (Pnx P)+240*Z.of_nat P+705<=15*childPrice (2*P+3) y.
Proof.
 intros ((J & _) & _) L. rewrite child_price. destruct (child_scale P) as (E & F). rewrite E. rewrite fourS in F.
 pose proof (row_constants.p4_lin (2*S P+2) ltac:(lia)) as V.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (2*S P+2)) ltac:(lia) L). nia.
Qed.
(* A child inside its law pays back three times the scale of the row above. *)
Lemma token_floor P x g : RegA P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*p4 (2*S P+2) -> 3*p4 (Pnx P)+6<=token P x g.
Proof.
 intros R H U. pose proof (price_floor _ _ R U). pose proof (OG_PE P). pose proof (four_pos (Pnx P)). unfold token,childToken.
 rewrite Z.mul_add_distr_r,Z.mul_1_l. unfold hitValue,mergeValue,PEof in *. lia.
Qed.
(* What the gap gf behind an overflowed word leaves over the fee of that parent, *)
Definition thirdGap (P:nat) (gf:N) := Z.of_N gf-child_cost.parentFee (2*P+3).
(* and it must hold the cells in which the child settles. *)
Definition childRoom P gf := 22*Z.of_nat (Pnx P)+52<=thirdGap P gf.
(* What the child sends on: this rest, less its price. *)
Definition further P x g gf := thirdGap P gf-bill P x g.
(* The gap that its token leaves in the row. *)
Definition returnGap P x g := (Z.to_N (token P x g)-2)%N.
(* A merge at the price x with the gap g behind it starts a child, if the value of the child is in its range. The child settles in a few
   blanks: they lower its value and the gap behind it alike, and neither the amount that it brings nor its token sees them. *)
Lemma merged_child P x g C : (13<=P)%nat -> merges P x C -> 24*Z.of_nat (PEof P)+40<=Z.of_N g ->
 let y:=hitValue P x (Z.of_N g) in 3<=y -> 15*y<44*p4 (2*S P+2) ->
 forall gf l r,childRoom P gf -> exists c,
 C l (train Long P (N.to_nat g) (WOv (PEof P) *> [S0]^^(N.to_nat gf) *> r)) -[tm]->+ c /\
 brings (Pnx P) (further P x g gf) (Z.to_N (token P x g)) l r c.
Proof.
 intros P0 M Hg y Lo Hi. assert (A:PEof P=S (2*P+3)) by (unfold PEof;lia).
 replace (2*S P+2)%nat with (PEof P) in Hi by (unfold PEof;lia). unfold merges in M. rewrite A in M,Hg,Hi.
 destruct (child_lives.leaves_child (2*P+3) _ _ _ g ltac:(lia) M Hg ltac:(right;exact Lo) Hi) as (_ & _ & Child). fold (hitValue P x (Z.of_N g)) in Child.
 replace (mergeValue P x+2*Z.of_nat (S (2*P+3))+mergeUnits P x+12) with ((128*p4 P+1)*x+OGc P+2) in Child by (unfold mergeUnits,PEof;lia). fold (token P x g) in Child.
 intros gf l r H. replace (2*(2*P+3)+2)%nat with (Pnx P) in Child by (unfold Pnx;lia).
 specialize (Child (N.to_nat gf)). cbv zeta in Child. rewrite N_nat_Z in Child. rewrite A. exact (Child (or_intror H) l r).
Qed.
Local Opaque token childPrice.
