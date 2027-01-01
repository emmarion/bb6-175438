(* The first price and the largest price of a row and the landing of all prices between them. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent mass_growth price_register size_costs size_level landing_residue row_merge.
From L3 Require Import size_row register_size.
Import child_behind_parent price_register mass_growth size_level size_costs size_row.
Local Open Scope Z_scope.
(* A row of growth l and shift k. A visit takes the price r to scG r, or one marker further to reG r.
   Its mass vL l k r is multiplied by l or by muL l. *)
Definition reG (l k r : Z) : Z := muL l * r + 4 * k.
Definition scG (l k r : Z) : Z := l * r + k.
Lemma vL_reG l k r : vL l k (reG l k r) = muL l * vL l k r.
Proof. unfold vL, reG, muL. ring. Qed.
Lemma vL_scG l k r : vL l k (scG l k r) = l * vL l k r.
Proof. unfold vL, scG. ring. Qed.
Definition spread l := (4*l+1)*(l*muL l+1).
Lemma spread_split l : lamNext l-1=(l-1)*spread l.
Proof. unfold lamNext,spread,muL. ring. Qed.
(* What a block with the first price a sends up from the gap of the block before:
   the constant of its size, ten times the price, and a multiple of the mass. *)
Definition linkGain A F l := let m:=muL l in spread l*(2*F*(m*(A*(l*m-1)-(4*l+1)))-A*m+4)+4*l*(m+5)+9.
Definition linkAt l k P a := 4+CONL P+10*a+linkGain (128*p4 P) (FF (2*P+3)) l*vL l k a.
(* The shift of the row above. *)
Definition kapLv l k P := spread l*((l-1)*(-4-CONL P)+10*k).
Lemma kapLv_form l k P c : kapLv l k P+(lamNext l-1)*c=spread l*((l-1)*(c-4-CONL P)+10*k).
Proof. rewrite spread_split. unfold kapLv. ring. Qed.
(* Two factors of the form w*(a-1)-1, one at growth l and one at growth l*mu. *)
Definition adjusted (w a:Z) := w*(a-1)-1.
Definition pairGain (l X:Z) := spread l*adjusted (128*X) l*adjusted (2048*X^2) (l*muL l).
Theorem link_mass l k P a :
 vL (lamNext l) (kapLv l k P) (linkAt l k P a)=spread l*(muL l*pairGain l (p4 P))*vL l k a.
Proof.
 unfold linkAt,FF. replace (2*P+3+2)%nat with (5+(P+P))%nat by lia. rewrite !p4plus.
 change (p4 5) with 1024. unfold kapLv,vL,linkGain,pairGain,adjusted,spread,lamNext,muL. ring.
Qed.
(* After a block the price is scG (reG (scG (reG a))), and the row above makes one visit. *)
Theorem link_next l k P a :
 linkAt l k P (scG l k (reG l k (scG l k (reG l k a))))=scG (lamNext l) (kapLv l k P) (linkAt l k P a).
Proof. unfold linkAt,kapLv,vL,linkGain,scG,reG,spread,lamNext,muL. ring. Qed.
(* The root is the row of growth 256. *)
Definition kap2K ka := kapLv 256 (crK ka) (PK ka).
Definition balanced ka := linkAt 256 (crK ka) (PK ka).
Lemma ceiling P : RegSz P -> p4 P<=AP P.
Proof. intro R. pose proof (L_A P). pose proof (size_costs.A_big P R). rewrite (AP_R P R). lia. Qed.
Lemma iter_mass l k f m : (forall x,vL l k (f x)=m*vL l k x) -> forall n x,vL l k (Nat.iter n f x)=m^Z.of_nat n*vL l k x.
Proof.
 intros F n x. induction n as [|n IH];[symmetry;apply Z.mul_1_l|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc,<-IH by lia. apply F.
Qed.
