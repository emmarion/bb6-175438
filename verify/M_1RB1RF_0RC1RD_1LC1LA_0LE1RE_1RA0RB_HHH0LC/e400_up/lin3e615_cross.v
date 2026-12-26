From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e203_ret lin3e221_loop lin3e223_place lin3e224_rear lin3e233_mark lin3e233_train lin3e279_rows lin3e366_train lin3e394_rows lin3e401_scale lin3e41_tow lin3e476_step lin3e525_bridge lin3e525_relay lin3e526_path lin3e529_join lin3e540_touch lin3e582_flow lin3e582_path lin3e582_step lin3e599_cross lin3e602_drive lin3e605_split lin3e612_all lin3e615_back lin3e615_edit lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e41_tow lin3e233_mark lin3e366_train lin3e224_rear lin3e394_rows lin3e526_path lin3e91_chain lin3e401_scale lin3e599_cross lin3e233_train lin3e582_path lin3e582_step lin3e525_relay.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3e279_rows lin3e203_ret lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bigToken carryData lin3e281_clear.cleared zoneT freeAt.
From L3 Require Import lin3e612_all lin3e615_edit lin3e529_join lin3e615_back lin3e582_flow lin3e602_drive.
Local Open Scope nat_scope.
Lemma open_plan P r p z e w :
 routeAt P r true p z false e w ->
 exists d ds row ss,
 dP d=P /\ shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 z=zoneT (d::ds) (row::ss) [] /\ e=sizeD (child_size (d::ds)) (p-2) /\
 w=newRows (d::ds) (row::ss) r p.
Proof.
 intro V. inversion V;subst.
 exists d,ds,row,ss. exact (conj eq_refl (conj H0 (conj H1 (conj eq_refl (conj eq_refl eq_refl))))).
Qed.
Local Opaque exitRear paidRows newRows.
Lemma drop_height a b : sizeD a b-3=z3 a b.
Proof. unfold sizeD. lia. Qed.
Definition sentBack n bare j Q e rho w c :=
 exists R v last,snd (exitRear bare j e rho)=den R 0inf /\
 (p4 (j+e)<=Z.of_nat v)%Z /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Lemma prepend_back n bare j Q e rho w c s :
 c -[tm]->+ s -> sentBack n bare j Q e rho w s -> sentBack n bare j Q e rho w c.
Proof.
 intros P (R & v & last & E & L & T & At).
 exists R,v,last. exact (conj E (conj L (conj (progress_trans _ _ _ _ P T) At))).
Qed.
Local Opaque power p4 shortPath crossed_rows lin3e227_relay.balanceAt.
Definition delivered n bare j Q p e f w c :=
 let k:=level n in let r:=atDate k Q in
 exists d ds row ss u x,
 shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 e=sizeD (child_size (d::ds)) (p-2) /\ w=newRows (d::ds) (row::ss) r p /\
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x /\
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p f (right_at bare j) c.
Lemma forward_plan n bare j f Q p z e w c :
 let k:=level n in p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 (power p<=Z.of_nat f)%Z /\ exists dst,c -[tm]->+ dst /\ delivered n bare j Q p e f w dst.
Proof.
 intros k P (Money & R & Eq & F) V.
 destruct (open_plan _ _ _ _ _ _ V) as (d & ds & row & ss & H & H0 & H1 & Z0 & E & W).
 rewrite Z0 in F. unfold atDate in H0.
 destruct (path_stop n _ R Q d ds row ss c H H0 F) as (mid & Path & u & x & C & Stop).
 pose proof (cross_budget _ _ _ P Money) as Paid.
 destruct (rows_cross _ _ _ _ _ _ _ _ _ _ _ H1 Paid Eq Stop) as (s & Run & Rows).
 split;[exact Paid|]. exists s. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 exists d,ds,row,ss,u,x.
 exact (conj H0 (conj H1 (conj E (conj W (conj C Rows))))).
Qed.
Lemma use_delivery n bare j f Q p e w s :
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (power p<=Z.of_nat f<=p4 (e-3))%Z ->
 delivered n bare j Q p e f w s -> sentBack n bare j Q e (f mod 4) w s.
Proof.
 intros Room Min Size (Paid & Top) (d & ds & row & ss & u & x & A & B & E & W & C & Rows).
 rewrite E in Size,Top |- *. rewrite W.
 rewrite drop_height in Top.
 exact (return_plan n bare j Q p f s d ds row ss u x Room Min Size (conj Paid Top) A B C Rows).
Qed.
Theorem keep_plan n bare j f Q p z e w c :
 let k:=level n in
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat f<=p4 (e-3))%Z -> p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 sentBack n bare j Q e (f mod 4) w c.
Proof.
 intros k Room Min Size Top P M V.
 destruct (forward_plan _ _ _ _ _ _ _ _ _ _ P M V) as (F & s & Path & D).
 exact (prepend_back _ _ _ _ _ _ _ _ _ Path
   (use_delivery _ _ _ _ _ _ _ _ _ Room Min Size (conj F Top) D)).
Qed.
